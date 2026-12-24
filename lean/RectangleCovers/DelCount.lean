module

public import RectangleCovers.DelHubs
public import Mathlib.Data.Fintype.BigOperators

/-! # Counting (Sections 6.4 and 6.6)

`Es P` takes the place of the list `E` in the paper. It is the set of all pairs `(a, b)` such that `[a, b)` is the
run of a private cell, `a` is not the left side of a late rectangle and `b` is not the right side of an early one.
For such pairs, condition (L2) of Definition 6.5 asks for nothing.

`card_Es_step` is the count in Proposition 6.6, `excess_next` counts the leaves that hubs receive in a step, and
`hubs_few` says that there are many hubs with at least two leaves. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.TPlan
variable {P : TPlan} {S : Nodes}

open Classical in
/-- All pairs `(a, b)` such that `[a, b)` is the run of a private cell of `P`, `a` is not the left side of a late
rectangle, and `b` is not the right side of an early one. -/
def Es (P : TPlan) : Finset (ℤ × ℤ) :=
  ((Finset.univ.image P.l) ×ˢ (Finset.univ.image P.r)).filter fun z =>
    (∃ x τ, Priv P.region x τ z.1 z.2) ∧ (∀ o, z.1 ≠ P.pL o) ∧ ∀ o, z.2 ≠ P.qE o

theorem mem_Es {z : ℤ × ℤ} :
    z ∈ P.Es ↔ (∃ x τ, Priv P.region x τ z.1 z.2) ∧ (∀ o, z.1 ≠ P.pL o) ∧ ∀ o, z.2 ≠ P.qE o := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.1 h).2
  · intro h
    obtain ⟨x, τ, hp⟩ := h.1
    obtain ⟨i, _, e1⟩ := run_left hp.run
    obtain ⟨j, _, e2⟩ := run_right hp.run
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ i, e1⟩,
      Finset.mem_image.2 ⟨j, Finset.mem_univ j, e2⟩⟩, h⟩

/-! ## The pairs of `P'`

Each end of a pair of `P'` is a side of a copy. We write it as (copy, side of `P`). By `xK_inj` there is only one
way to do this. -/

/-- two ends, each one written as (copy, side of `P`) -/
abbrev Quad (P : TPlan) (S : Nodes) : Type := (P.Copy S × ℤ) × (P.Copy S × ℤ)

/-- The entries of the list in Proposition 6.6. The first part contains the pairs (3), one for every inserted copy
and every pair in `Es P`. The second part contains one pair for every base copy and every pair in `Es P`: these
are the pairs (1), and for a node the first one of its two pairs (2). The third part contains the second pairs of
the nodes, one for every base copy. -/
abbrev Listed (P : TPlan) (S : Nodes) : Type :=
  (P.Ins S × {z // z ∈ P.Es}) ⊕ (((P.O × P.O) × {z // z ∈ P.Es}) ⊕ ((P.O × P.O) × S.N))

/-- The entry of the list may stand for the pair `q` of `P'`: the ends of `q` are among those that the proposition
allows. The last condition in the second part says that the first pair of a node ends at the side `ρ_t` of the
base copy. -/
def Rep (P : TPlan) (S : Nodes) : P.Listed S → P.Quad S → Prop
  | Sum.inl (κ, z), q => q = ((Sum.inr κ, z.1.1), (Sum.inr κ, z.1.2))
  | Sum.inr (Sum.inl ((i, j), z)), q =>
    (q.1 = (Sum.inl (i, j), z.1.1) ∨ ∃ t, z.1.1 = S.c t ∧ q.1 = (Sum.inr (Sum.inr (t, j)), P.pE i)) ∧
    (q.2 = (Sum.inl (i, j), z.1.2) ∨ ∃ t, z.1.2 = S.rho t ∧ q.2 = (Sum.inr (Sum.inl (t, i)), P.qL j)) ∧
    ∀ t, z.1.1 = S.c t → z.1.2 = S.rho t → q.2 = (Sum.inl (i, j), z.1.2)
  | Sum.inr (Sum.inr ((i, j), t)), q => q = ((Sum.inl (i, j), S.c t), (Sum.inr (Sum.inl (t, i)), P.qL j))

theorem side_eq {k k' : P.Copy S} {y y' : ℤ} (e : ((k, y) : P.Copy S × ℤ) = (k', y')) : k = k' ∧ y = y' :=
  Prod.ext_iff.1 e

theorem side_ne {x : P.O × P.O} {κ : P.Ins S} {y y' : ℤ} (e : ((Sum.inl x, y) : P.Copy S × ℤ) = (Sum.inr κ, y')) : False :=
  absurd (side_eq e).1 Sum.inl_ne_inr

theorem ins_eq {κ κ' : P.Ins S} (e : (Sum.inr κ : P.Copy S) = Sum.inr κ') : κ = κ' := Sum.inr.inj e
theorem base_eq {x x' : P.O × P.O} (e : (Sum.inl x : P.Copy S) = Sum.inl x') : x = x' := Sum.inl.inj e

/-- **Different entries of the list are different pairs** (Section 6.4): the two ends of a pair determine the
entry. The indices of the copies and of the nodes may be equal or different. -/
theorem rep_inj (hP : P.Good) (hS : P.NodesGood S) {d d' : P.Listed S} {q : P.Quad S} (h : P.Rep S d q) (h' : P.Rep S d' q) :
    d = d' := by
  -- two entries from different parts of the list
  have m1 : ∀ κ z x z', P.Rep S (Sum.inl (κ, z)) q → P.Rep S (Sum.inr (Sum.inl (x, z'))) q → False := by
    rintro κ z ⟨i, j⟩ z' h ⟨h1, h2, _⟩
    have h0 : q = ((Sum.inr κ, z.1.1), (Sum.inr κ, z.1.2)) := h
    subst h0
    rcases h1 with h1 | ⟨t, _, h1⟩
    · exact side_ne h1.symm
    · rcases h2 with h2 | ⟨t', _, h2⟩
      · exact side_ne h2.symm
      · have e1 := ins_eq (side_eq h1).1
        have e2 := ins_eq (side_eq h2).1
        exact Sum.inl_ne_inr (e2.symm.trans e1)
  have m2 : ∀ κ z x t, P.Rep S (Sum.inl (κ, z)) q → P.Rep S (Sum.inr (Sum.inr (x, t))) q → False := by
    rintro κ z ⟨i, j⟩ t h h'
    have h0 : q = ((Sum.inr κ, z.1.1), (Sum.inr κ, z.1.2)) := h
    have h0' : q = ((Sum.inl (i, j), S.c t), (Sum.inr (Sum.inl (t, i)), P.qL j)) := h'
    exact side_ne (Prod.ext_iff.1 (h0'.symm.trans h0)).1
  have m3 : ∀ x z x' t, P.Rep S (Sum.inr (Sum.inl (x, z))) q → P.Rep S (Sum.inr (Sum.inr (x', t))) q → False := by
    rintro ⟨i, j⟩ z ⟨i', j'⟩ t ⟨h1, h2, h3⟩ h'
    have h0 : q = ((Sum.inl (i', j'), S.c t), (Sum.inr (Sum.inl (t, i')), P.qL j')) := h'
    subst h0
    rcases h1 with h1 | ⟨t', _, h1⟩
    · have e1 : z.1.1 = S.c t := (side_eq h1).2.symm
      rcases h2 with h2 | ⟨t', e2, h2⟩
      · exact side_ne h2.symm
      · have e3 := Sum.inl.inj (ins_eq (side_eq h2).1)
        have e4 : t = t' := (Prod.ext_iff.1 e3).1
        subst e4
        exact side_ne (h3 t e1 e2).symm
    · exact side_ne h1
  rcases d with ⟨κ, z⟩ | ⟨⟨i, j⟩, z⟩ | ⟨⟨i, j⟩, t⟩ <;> rcases d' with ⟨κ', z'⟩ | ⟨⟨i', j'⟩, z'⟩ | ⟨⟨i', j'⟩, t'⟩
  · have h0 : q = ((Sum.inr κ, z.1.1), (Sum.inr κ, z.1.2)) := h
    have h0' : q = ((Sum.inr κ', z'.1.1), (Sum.inr κ', z'.1.2)) := h'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h0.symm.trans h0')
    have e3 := ins_eq (side_eq e1).1
    have e4 : z = z' := Subtype.ext (Prod.ext (side_eq e1).2 (side_eq e2).2)
    rw [e3, e4]
  · exact (m1 _ _ _ _ h h').elim
  · exact (m2 _ _ _ _ h h').elim
  · exact (m1 _ _ _ _ h' h).elim
  · obtain ⟨h1, h2, _⟩ := h
    obtain ⟨h1', h2', _⟩ := h'
    have a1 : (i = i' ∧ j = j') ∧ z.1.1 = z'.1.1 := by
      rcases h1 with h1 | ⟨t, e, h1⟩ <;> rcases h1' with h1' | ⟨t', e', h1'⟩
      · have e1 := side_eq (h1.symm.trans h1')
        exact ⟨Prod.ext_iff.1 (base_eq e1.1), e1.2⟩
      · exact (side_ne (h1.symm.trans h1')).elim
      · exact (side_ne (h1'.symm.trans h1)).elim
      · have e1 := side_eq (h1.symm.trans h1')
        have e2 := Prod.ext_iff.1 (Sum.inr.inj (ins_eq e1.1))
        have e3 : t = t' := e2.1
        exact ⟨⟨pE_inj hP e1.2, e2.2⟩, by rw [e, e', e3]⟩
    have a2 : z.1.2 = z'.1.2 := by
      rcases h2 with h2 | ⟨t, e, h2⟩ <;> rcases h2' with h2' | ⟨t', e', h2'⟩
      · exact (side_eq (h2.symm.trans h2')).2
      · exact (side_ne (h2.symm.trans h2')).elim
      · exact (side_ne (h2'.symm.trans h2)).elim
      · have e1 := side_eq (h2.symm.trans h2')
        have e2 := Prod.ext_iff.1 (Sum.inl.inj (ins_eq e1.1))
        have e3 : t = t' := e2.1
        rw [e, e', e3]
    have a3 : z = z' := Subtype.ext (Prod.ext a1.2 a2)
    rw [a1.1.1, a1.1.2, a3]
  · exact (m3 _ _ _ _ h h').elim
  · exact (m2 _ _ _ _ h' h).elim
  · exact (m3 _ _ _ _ h' h).elim
  · have h0 : q = ((Sum.inl (i, j), S.c t), (Sum.inr (Sum.inl (t, i)), P.qL j)) := h
    have h0' : q = ((Sum.inl (i', j'), S.c t'), (Sum.inr (Sum.inl (t', i')), P.qL j')) := h'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h0.symm.trans h0')
    have e3 := base_eq (side_eq e1).1
    have e4 := hS.c_inj t t' (side_eq e1).2
    rw [e3, e4]

/-- the pair `q` as a pair of sides of `P'` -/
def val (P : TPlan) (S : Nodes) (q : P.Quad S) : ℤ × ℤ := (P.xK S q.1.1 q.1.2, P.xK S q.2.1 q.2.2)

/-- Both ends of `q` are copies of numbers strictly between `-M` and `M`, like the sides of `P`. -/
def InR (P : TPlan) (S : Nodes) (q : P.Quad S) : Prop := (-P.M < q.1.2 ∧ q.1.2 < P.M) ∧ (-P.M < q.2.2 ∧ q.2.2 < P.M)

/-- The two sides of `P'` determine `q`. -/
theorem val_inj (hP : P.Good) (hS : P.NodesGood S) {q q' : P.Quad S} (h : P.InR S q) (h' : P.InR S q')
    (e : P.val S q = P.val S q') : q = q' := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain ⟨e3, e4⟩ := xK_inj hP hS h.1 h'.1 e1
  obtain ⟨e5, e6⟩ := xK_inj hP hS h.2 h'.2 e2
  exact Prod.ext (Prod.ext e3 e4) (Prod.ext e5 e6)

/-- If `q` is the run of a private cell of `P'`, and if no end of `q` is a copy of an excluded side in an inserted
copy, then `q` gives an element of `Es P'`. -/
theorem val_mem (hP : P.Good) (hS : P.NodesGood S) {q : P.Quad S} (h : P.InR S q)
    (hp : ∃ x τ, Priv (P.step S).region x τ (P.xK S q.1.1 q.1.2) (P.xK S q.2.1 q.2.2))
    (h1 : (∃ x, q.1.1 = Sum.inl x) ∨ ∀ o, q.1.2 ≠ P.pL o) (h2 : (∃ x, q.2.1 = Sum.inl x) ∨ ∀ o, q.2.2 ≠ P.qE o) :
    P.val S q ∈ (P.step S).Es := by
  refine mem_Es.2 ⟨hp, ?_, ?_⟩
  · rintro ⟨κ, o⟩ e
    have e' : P.xK S q.1.1 q.1.2 = P.xK S (Sum.inr κ) (P.pL o) := e
    obtain ⟨e1, e2⟩ := xK_inj hP hS h.1 (hP.pL_mem o) e'
    rcases h1 with ⟨x, h1⟩ | h1
    · exact Sum.inl_ne_inr (h1.symm.trans e1)
    · exact h1 o e2
  · rintro ⟨κ, o⟩ e
    have e' : P.xK S q.2.1 q.2.2 = P.xK S (Sum.inr κ) (P.qE o) := e
    obtain ⟨e1, e2⟩ := xK_inj hP hS h.2 (hP.qE_mem o) e'
    rcases h2 with ⟨x, h2⟩ | h2
    · exact Sum.inl_ne_inr (h2.symm.trans e1)
    · exact h2 o e2

/-- **Proposition 6.6, (L1).** Every entry of the list stands for some element of `Es P'`. -/
theorem exists_rep (hP : P.Good) (hS : P.NodesGood S) (d : P.Listed S) :
    ∃ q, P.Rep S d q ∧ P.InR S q ∧ P.val S q ∈ (P.step S).Es := by
  rcases d with ⟨κ, z⟩ | ⟨⟨i, j⟩, z⟩ | ⟨⟨i, j⟩, t⟩
  · obtain ⟨⟨x, τ, hp⟩, h1, h2⟩ := mem_Es.1 z.2
    obtain ⟨la, lb⟩ := run_mem hP hp.run
    refine ⟨((Sum.inr κ, z.1.1), (Sum.inr κ, z.1.2)), rfl, ⟨la, lb⟩, val_mem hP hS ⟨la, lb⟩ ?_ (Or.inr h1) (Or.inr h2)⟩
    rcases κ with ⟨t, i⟩ | ⟨t, j⟩
    · exact ⟨_, _, priv_C hP hS t i hp h1⟩
    · exact ⟨_, _, priv_D hP hS t j hp h2⟩
  · obtain ⟨⟨x, τ, hp⟩, h1, h2⟩ := mem_Es.1 z.2
    obtain ⟨la, lb⟩ := run_mem hP hp.run
    by_cases hn : ∃ t, z.1.1 = S.c t ∧ z.1.2 = S.rho t
    · obtain ⟨t, e1, e2⟩ := hn
      refine ⟨((Sum.inr (Sum.inr (t, j)), P.pE i), (Sum.inl (i, j), z.1.2)), ⟨Or.inr ⟨t, e1, rfl⟩, Or.inl rfl, fun _ _ _ => rfl⟩,
        ⟨hP.pE_mem i, lb⟩, val_mem hP hS ⟨hP.pE_mem i, lb⟩
          ⟨P.phi S (Sum.inl (i, j)) (S.u t), P.beta S (Sum.inl (t, i)), ?_⟩ (Or.inr fun o => HubsGood.pE_ne_pL hP i o) (Or.inl ⟨_, rfl⟩)⟩
      show Priv (P.step S).region _ _ (P.xK S (Sum.inr (Sum.inr (t, j))) (P.pE i)) (P.xK S (Sum.inl (i, j)) z.1.2)
      rw [e2]
      exact priv_left hP hS t i j
    · obtain ⟨x', s', a', b', hp', ha, hb⟩ := priv_some hP hS i j hp fun t e => hn ⟨t, e⟩
      have hn' : ∀ q : P.Quad S, ∀ t, z.1.1 = S.c t → z.1.2 = S.rho t → q.2 = (Sum.inl (i, j), z.1.2) :=
        fun q t e1 e2 => (hn ⟨t, e1, e2⟩).elim
      rcases ha with ha | ⟨t, e1, ha⟩ <;> rcases hb with hb | ⟨t', e2, hb⟩ <;> subst ha <;> subst hb
      · exact ⟨((Sum.inl (i, j), z.1.1), (Sum.inl (i, j), z.1.2)), ⟨Or.inl rfl, Or.inl rfl, hn' _⟩, ⟨la, lb⟩,
          val_mem hP hS ⟨la, lb⟩ ⟨_, _, hp'⟩ (Or.inl ⟨_, rfl⟩) (Or.inl ⟨_, rfl⟩)⟩
      · exact ⟨((Sum.inl (i, j), z.1.1), (Sum.inr (Sum.inl (t', i)), P.qL j)), ⟨Or.inl rfl, Or.inr ⟨t', e2, rfl⟩, hn' _⟩,
          ⟨la, hP.qL_mem j⟩, val_mem hP hS ⟨la, hP.qL_mem j⟩ ⟨_, _, hp'⟩ (Or.inl ⟨_, rfl⟩)
            (Or.inr fun o => HubsGood.qL_ne_qE hP j o)⟩
      · exact ⟨((Sum.inr (Sum.inr (t, j)), P.pE i), (Sum.inl (i, j), z.1.2)), ⟨Or.inr ⟨t, e1, rfl⟩, Or.inl rfl, hn' _⟩,
          ⟨hP.pE_mem i, lb⟩, val_mem hP hS ⟨hP.pE_mem i, lb⟩ ⟨_, _, hp'⟩ (Or.inr fun o => HubsGood.pE_ne_pL hP i o)
            (Or.inl ⟨_, rfl⟩)⟩
      · exact ⟨((Sum.inr (Sum.inr (t, j)), P.pE i), (Sum.inr (Sum.inl (t', i)), P.qL j)),
          ⟨Or.inr ⟨t, e1, rfl⟩, Or.inr ⟨t', e2, rfl⟩, hn' _⟩, ⟨hP.pE_mem i, hP.qL_mem j⟩,
          val_mem hP hS ⟨hP.pE_mem i, hP.qL_mem j⟩ ⟨_, _, hp'⟩ (Or.inr fun o => HubsGood.pE_ne_pL hP i o)
            (Or.inr fun o => HubsGood.qL_ne_qE hP j o)⟩
  · have hc := c_mem hP hS t
    exact ⟨((Sum.inl (i, j), S.c t), (Sum.inr (Sum.inl (t, i)), P.qL j)), rfl, ⟨hc, hP.qL_mem j⟩,
      val_mem hP hS ⟨hc, hP.qL_mem j⟩ ⟨_, _, priv_right hP hS t i j⟩ (Or.inl ⟨_, rfl⟩)
        (Or.inr fun o => HubsGood.qL_ne_qE hP j o)⟩

/-- **The count in Proposition 6.6**, for the number of copies used here:
`|Es P'| ≥ (A^2 + 2 A N) |Es P| + A^2 N`. The last term is there because every node gives two pairs in every base
copy. -/
theorem card_Es_step (hP : P.Good) (hS : P.NodesGood S) :
    P.copies S * P.Es.card + Fintype.card P.O * Fintype.card P.O * Fintype.card S.N ≤ (P.step S).Es.card := by
  classical
  choose f hf1 hf2 hf3 using exists_rep hP hS
  have h1 : Function.Injective fun d => (⟨P.val S (f d), hf3 d⟩ : {z // z ∈ (P.step S).Es}) := by
    intro d d' e
    have e1 : P.val S (f d) = P.val S (f d') := congrArg Subtype.val e
    have e2 := val_inj hP hS (hf2 d) (hf2 d') e1
    have e3 := hf1 d'
    rw [← e2] at e3
    exact rep_inj hP hS (hf1 d) e3
  have h2 := Fintype.card_le_of_injective _ h1
  have h3 : Fintype.card {z // z ∈ (P.step S).Es} = (P.step S).Es.card := Fintype.card_coe _
  have h4 : Fintype.card {z // z ∈ P.Es} = P.Es.card := Fintype.card_coe _
  have h5 : Fintype.card (P.Ins S) = 2 * (Fintype.card S.N * Fintype.card P.O) := by
    show Fintype.card ((S.N × P.O) ⊕ (S.N × P.O)) = _
    rw [Fintype.card_sum, Fintype.card_prod]
    omega
  have h6 : Fintype.card (P.Listed S) =
      P.copies S * P.Es.card + Fintype.card P.O * Fintype.card P.O * Fintype.card S.N := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, h4, h5]
    unfold copies
    ring
  rw [h6, h3] at h2
  exact h2

/-! ## The leaves -/

namespace HubsGood
variable {h : P.Hubs}

/-- The number of leaves beyond the first `L + 1` leaves of their hub, summed over all hubs. (A hub with fewer
leaves counts 0.) -/
def excess (h : P.Hubs) (L : ℕ) : ℕ := ∑ u, (h.deg u - (L + 1))

/-- This is 0 if `L` is the number of all leaves. -/
theorem excess_zero (h : P.Hubs) : excess h (Fintype.card h.V) = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  have h1 : h.deg u ≤ Fintype.card h.V := Finset.card_le_univ _
  omega

/-- There are many hubs with at least two leaves, because there are twice as many leaves as hubs. -/
theorem hubs_few (g : HubsGood h) (L : ℕ) : Fintype.card h.U ≤ Fintype.card h.HN * L + excess h L := by
  classical
  have h1 : ∀ u, h.deg u ≤ 1 + (if 2 ≤ h.deg u then L else 0) + (h.deg u - (L + 1)) := by
    intro u
    split_ifs <;> omega
  have h2 : ∑ u, h.deg u ≤ ∑ u, (1 + (if 2 ≤ h.deg u then L else 0) + (h.deg u - (L + 1))) :=
    Finset.sum_le_sum fun u _ => h1 u
  have h3 : ∑ _u : h.U, 1 = Fintype.card h.U := by
    exact (Finset.card_eq_sum_ones _).symm
  have h4 : ∑ u, (if 2 ≤ h.deg u then L else 0) = Fintype.card h.HN * L := by
    rw [← Finset.sum_filter, Fintype.card_subtype]
    exact Finset.sum_const_nat fun _ _ => rfl
  have h5 : ∑ u, (h.deg u - (L + 1)) = excess h L := rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h3, h4, h5, sum_deg, g.two] at h2
  omega

/-- the hub of `P'` that receives the node leaf of `t` in the base copy `B_(i,j)` -/
def target (g : HubsGood h) (w : (P.O × P.O) × h.HN) : g.next.U := g.next.hub ((Sum.inl w.1, g.nl w.2) : P.Copy g.nodes × h.V)

open Classical in
/-- the number of leaves that the hub `y` of `P'` receives in this way -/
def received (g : HubsGood h) (y : g.next.U) : ℕ := (Finset.univ.filter fun w => g.target w = y).card

/-- Altogether, `A^2 N` leaves are received. -/
theorem sum_received (g : HubsGood h) :
    ∑ y, g.received y = Fintype.card P.O * Fintype.card P.O * Fintype.card h.HN := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise (f := g.target) (s := Finset.univ) (t := Finset.univ)
    (fun w _ => Finset.mem_coe.2 (Finset.mem_univ (g.target w)))
  have h2 : (Finset.univ : Finset ((P.O × P.O) × h.HN)).card = Fintype.card P.O * Fintype.card P.O * Fintype.card h.HN := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
  rw [← h2, h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold received
  congr

/-- The copy of a hub has at most as many leaves as the hub itself, plus those that it receives. -/
theorem deg_next (g : HubsGood h) (k : P.Copy g.nodes) (u : h.U) :
    g.next.deg ((k, u) : P.Copy g.nodes × h.U) ≤ h.deg u + g.received ((k, u) : P.Copy g.nodes × h.U) := by
  classical
  have h1 : (Finset.univ.filter fun y : g.next.V => g.next.hub y = ((k, u) : P.Copy g.nodes × h.U)) ⊆
      ((Finset.univ.filter fun v => h.hub v = u).image fun v => ((k, v) : P.Copy g.nodes × h.V)) ∪
      ((Finset.univ.filter fun w => g.target w = ((k, u) : P.Copy g.nodes × h.U)).image
        fun w => ((Sum.inl w.1, g.nl w.2) : P.Copy g.nodes × h.V)) := by
    rintro ⟨k', v⟩ hy
    have e : g.hub' (k', v) = (k, u) := (Finset.mem_filter.1 hy).2
    by_cases hn : ∃ x t, k' = Sum.inl x ∧ g.nl t = v
    · obtain ⟨x, t, rfl, rfl⟩ := hn
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, t), Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩, rfl⟩)
    · have e1 : g.hub' (k', v) = (k', h.hub v) := by
        rcases k' with ⟨i, j⟩ | κ
        · exact g.hub'_plain (fun t e2 => hn ⟨(i, j), t, rfl, e2⟩) i j
        · rfl
      obtain ⟨e2, e3⟩ := Prod.ext_iff.1 (e1.symm.trans e)
      have e2' : k' = k := e2
      have e3' : h.hub v = u := e3
      subst e2'
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, e3'⟩, rfl⟩)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := h2.trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have e1 : g.next.deg ((k, u) : P.Copy g.nodes × h.U) =
      (Finset.univ.filter fun y : g.next.V => g.next.hub y = ((k, u) : P.Copy g.nodes × h.U)).card := by
    unfold Hubs.deg; congr
  have e2 : h.deg u = (Finset.univ.filter fun v => h.hub v = u).card := by unfold Hubs.deg; congr
  have e3 : g.received ((k, u) : P.Copy g.nodes × h.U) =
      (Finset.univ.filter fun w => g.target w = ((k, u) : P.Copy g.nodes × h.U)).card := by unfold received; congr
  rw [e1, e2, e3]
  exact h3

/-- So the excess of `P'` is at most the excess of all copies of `P` together, plus the number of the received leaves. -/
theorem excess_next (g : HubsGood h) (L : ℕ) : excess g.next L ≤
    P.copies g.nodes * excess h L + Fintype.card P.O * Fintype.card P.O * Fintype.card h.HN := by
  have h1 : excess g.next L ≤ ∑ y : P.Copy g.nodes × h.U, ((h.deg y.2 - (L + 1)) + g.received y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have h2 := g.deg_next y.1 y.2
    show g.next.deg ((y.1, y.2) : P.Copy g.nodes × h.U) - (L + 1) ≤
      (h.deg y.2 - (L + 1)) + g.received ((y.1, y.2) : P.Copy g.nodes × h.U)
    omega
  have h2 : ∑ y : P.Copy g.nodes × h.U, (h.deg y.2 - (L + 1)) = P.copies g.nodes * excess h L := by
    rw [Fintype.sum_prod_type, ← card_Copy]
    exact Finset.sum_const_nat fun _ _ => rfl
  have h3 : ∀ f r : P.Copy g.nodes × h.U → ℕ, ∑ y, (f y + r y) = ∑ y, f y + ∑ y, r y := fun _ _ => Finset.sum_add_distrib
  have h4 := h3 (fun y => h.deg y.2 - (L + 1)) (fun y => g.received y)
  exact h1.trans (h4.trans (congrArg₂ (· + ·) h2 g.sum_received)).le

end HubsGood
end RectangleCovers.TPlan
