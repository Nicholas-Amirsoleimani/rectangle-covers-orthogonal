module

public import RectangleCovers.StepGood

/-! # Counting (Section 4.3)

The three families of runs of `P'` are numbered by `(O × D) ⊕ (N × D) ⊕ (N × O)`.

There is one difference from the paper, which uses (H4) for family (1). Here (H4) is not assumed. If `(a, b)`
is a run of `P` that ends at the right side `ρ_u` of a node `u`, but is not the run `(c_u, ρ_u)` in (H3), then the
pair `(B_o a, C_u q_o)` may take the place of `(B_o a, B_o b)`. It belongs to no other family, because the pairs
of family (2) that end at `C_u q_o` do not begin at `B_o a`. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Plan
variable {P : Plan}

/-- What the pair `w` with a given number looks like. The number `c t` is the left end of the run in (H3).
* Family (1): `(B_o a, B_o b)`, or `(B_o a, C_u q_o)` if `b = ρ_u` and `a ≠ c_u`.
* Family (2): `(C_t a, C_t b)`, or `(B_o c_t, C_t b)` if `a = p_o`.
* Family (3): `(C_t p_o, C_t q_o)`. -/
def Shape (P : Plan) (c : P.N → ℤ) : (P.O × P.D) ⊕ (P.N × P.D) ⊕ (P.N × P.O) → ℤ × ℤ → Prop
  | Sum.inl (o, z), w => w.1 = P.xB o z.1.1 ∧
      (w.2 = P.xB o z.1.2 ∨ ∃ u, z.1.2 = P.rho u ∧ z.1.1 ≠ c u ∧ w.2 = P.xC u (P.q o))
  | Sum.inr (Sum.inl (t, z)), w => w.2 = P.xC t z.1.2 ∧
      ((∀ o, P.p o ≠ z.1.1) ∧ w.1 = P.xC t z.1.1 ∨ ∃ o, P.p o = z.1.1 ∧ w.1 = P.xB o (c t))
  | Sum.inr (Sum.inr (t, o)), w => w.1 = P.xC t (P.p o) ∧ w.2 = P.xC t (P.q o)

/-- The ends of a run lie in `[0, M)`. -/
theorem D_bounds (hP : P.Good) {a b : ℤ} (h : (a, b) ∈ P.D) : (0 ≤ a ∧ a < P.M) ∧ 0 ≤ b ∧ b < P.M := by
  obtain ⟨σ, hσ⟩ := (mem_D hP).1 h
  exact (hσ.bounds hP).2

/-- For every number, `P'` has a run of this shape. -/
theorem exists_shape (hP : P.Good) {c : P.N → ℤ} (hc : ∀ t, P.Run (P.tau t) (c t) (P.rho t)) (n) :
    ∃ w ∈ P.step.D, Shape P c n w := by
  rcases n with ⟨o, ⟨⟨a, b⟩, hz⟩⟩ | ⟨t, ⟨⟨a, b⟩, hz⟩⟩ | ⟨t, o⟩
  · obtain ⟨σ, h'⟩ := (mem_D hP).1 hz
    have h : P.Run σ a b := h'
    by_cases h1 : ∃ u, b = P.rho u ∧ a = c u
    · obtain ⟨u, hb, ha⟩ := h1
      subst hb ha
      have h3 : ∀ v, P.tau v < P.tau u → P.rho v ≠ P.rho u := by
        intro v hv e
        have h2 := hP.rho_inj v u e
        subst h2
        exact lt_irrefl _ hv
      exact ⟨(P.xB o (c u), P.xB o (P.rho u)), (mem_D hP.step).2 ⟨_, base_run hP (hc u) o h3⟩, rfl, Or.inl rfl⟩
    · by_cases h2 : ∃ u, P.tau u < σ ∧ P.rho u = b
      · obtain ⟨u, hu, hb⟩ := h2
        exact ⟨(P.xB o a, P.xC u (P.q o)), (mem_D hP.step).2 ⟨_, base_run_stub hP h o hu hb⟩, rfl,
          Or.inr ⟨u, hb.symm, fun e => h1 ⟨u, hb.symm, e⟩, rfl⟩⟩
      · exact ⟨(P.xB o a, P.xB o b), (mem_D hP.step).2 ⟨_, base_run hP h o fun u hu e => h2 ⟨u, hu, e⟩⟩, rfl,
          Or.inl rfl⟩
  · obtain ⟨σ', h'⟩ := (mem_D hP).1 hz
    have h'' : P.Run σ' a b := h'
    obtain ⟨σ, hσ, h⟩ := h''.early hP
    by_cases h1 : ∃ o, P.p o = a
    · obtain ⟨o, ho⟩ := h1
      subst ho
      exact ⟨(P.xB o (c t), P.xC t b), (mem_D hP.step).2 ⟨_, ins_run_open hP h hσ (hc t)⟩, rfl,
        Or.inr ⟨o, rfl, rfl⟩⟩
    · exact ⟨(P.xC t a, P.xC t b), (mem_D hP.step).2 ⟨_, ins_run hP h hσ (fun o ho => h1 ⟨o, ho⟩) t⟩, rfl,
        Or.inl ⟨fun o ho => h1 ⟨o, ho⟩, rfl⟩⟩
  · exact ⟨(P.xC t (P.p o), P.xC t (P.q o)), (mem_D hP.step).2 ⟨_, open_run hP.step (P.stub t o)⟩, rfl, rfl⟩

/-- The families (1) and (2) have no pair in common. -/
theorem shape_BC (hP : P.Good) {c : P.N → ℤ} (hc : ∀ t, P.Run (P.tau t) (c t) (P.rho t)) {o t z z' w}
    (h : Shape P c (Sum.inl (o, z)) w) (h' : Shape P c (Sum.inr (Sum.inl (t, z'))) w) : False := by
  obtain ⟨⟨a, b⟩, hz⟩ := z
  obtain ⟨⟨a', b'⟩, hz'⟩ := z'
  obtain ⟨ha, hb⟩ := D_bounds hP hz
  obtain ⟨ha', hb'⟩ := D_bounds hP hz'
  have h1 : w.1 = P.xB o a := h.1
  have h2 : w.2 = P.xB o b ∨ ∃ u, b = P.rho u ∧ a ≠ c u ∧ w.2 = P.xC u (P.q o) := h.2
  have h3 : w.2 = P.xC t b' := h'.1
  have h4 : ((∀ o, P.p o ≠ a') ∧ w.1 = P.xC t a') ∨ ∃ o, P.p o = a' ∧ w.1 = P.xB o (c t) := h'.2
  have hct := ((hc t).bounds hP).2.1
  rcases h2 with h2 | ⟨u, _, hu, h2⟩
  · exact xB_ne_xC hP hb hb' (h2.symm.trans h3)
  · obtain ⟨e1, _⟩ := (xC_inj hP (hP.q_mem o) hb').1 (h2.symm.trans h3)
    subst e1
    rcases h4 with ⟨_, h4⟩ | ⟨o', _, h4⟩
    · exact xB_ne_xC hP ha ha' (h1.symm.trans h4)
    · exact hu ((xB_inj hP ha hct).1 (h1.symm.trans h4)).2

/-- The families (1) and (3) have no pair in common. -/
theorem shape_BZ (hP : P.Good) {c : P.N → ℤ} {o t z o' w}
    (h : Shape P c (Sum.inl (o, z)) w) (h' : Shape P c (Sum.inr (Sum.inr (t, o'))) w) : False := by
  obtain ⟨⟨a, b⟩, hz⟩ := z
  obtain ⟨ha, _⟩ := D_bounds hP hz
  have h1 : w.1 = P.xB o a := h.1
  have h2 : w.1 = P.xC t (P.p o') := h'.1
  exact xB_ne_xC hP ha (hP.p_mem o') (h1.symm.trans h2)

/-- The families (2) and (3) have no pair in common. -/
theorem shape_CZ (hP : P.Good) {c : P.N → ℤ} (hc : ∀ t, P.Run (P.tau t) (c t) (P.rho t)) {t t' z o w}
    (h : Shape P c (Sum.inr (Sum.inl (t, z))) w) (h' : Shape P c (Sum.inr (Sum.inr (t', o))) w) : False := by
  obtain ⟨⟨a, b⟩, hz⟩ := z
  obtain ⟨ha, _⟩ := D_bounds hP hz
  have h1 : ((∀ o, P.p o ≠ a) ∧ w.1 = P.xC t a) ∨ ∃ o, P.p o = a ∧ w.1 = P.xB o (c t) := h.2
  have h2 : w.1 = P.xC t' (P.p o) := h'.1
  have hct := ((hc t).bounds hP).2.1
  rcases h1 with ⟨h3, h1⟩ | ⟨o', _, h1⟩
  · exact h3 o ((xC_inj hP ha (hP.p_mem o)).1 (h1.symm.trans h2)).2.symm
  · exact xB_ne_xC hP hct (hP.p_mem o) (h1.symm.trans h2)

/-- Pairs with different numbers are different. -/
theorem shape_inj (hP : P.Good) {c : P.N → ℤ} (hc : ∀ t, P.Run (P.tau t) (c t) (P.rho t)) {n n' w}
    (h : Shape P c n w) (h' : Shape P c n' w) : n = n' := by
  rcases n with ⟨o, z⟩ | ⟨t, z⟩ | ⟨t, o⟩
  · rcases n' with ⟨o', z'⟩ | ⟨t', z'⟩ | ⟨t', o'⟩
    · obtain ⟨⟨a, b⟩, hz⟩ := z
      obtain ⟨⟨a', b'⟩, hz'⟩ := z'
      obtain ⟨ha, hb⟩ := D_bounds hP hz
      obtain ⟨ha', hb'⟩ := D_bounds hP hz'
      have h1 : w.1 = P.xB o a := h.1
      have h2 : w.2 = P.xB o b ∨ ∃ u, b = P.rho u ∧ a ≠ c u ∧ w.2 = P.xC u (P.q o) := h.2
      have h3 : w.1 = P.xB o' a' := h'.1
      have h4 : w.2 = P.xB o' b' ∨ ∃ u, b' = P.rho u ∧ a' ≠ c u ∧ w.2 = P.xC u (P.q o') := h'.2
      obtain ⟨e1, e2⟩ := (xB_inj hP ha ha').1 (h1.symm.trans h3)
      have e3 : b = b' := by
        rcases h2 with h2 | ⟨u, hu, _, h2⟩
        · rcases h4 with h4 | ⟨v, _, _, h4⟩
          · exact ((xB_inj hP hb hb').1 (h2.symm.trans h4)).2
          · exact absurd (h2.symm.trans h4) (xB_ne_xC hP hb (hP.q_mem o'))
        · rcases h4 with h4 | ⟨v, hv, _, h4⟩
          · exact absurd (h4.symm.trans h2) (xB_ne_xC hP hb' (hP.q_mem o))
          · have e4 := ((xC_inj hP (hP.q_mem o) (hP.q_mem o')).1 (h2.symm.trans h4)).1
            rw [hu, hv, e4]
      subst e1 e2 e3
      rfl
    · exact (shape_BC hP hc h h').elim
    · exact (shape_BZ hP h h').elim
  · rcases n' with ⟨o', z'⟩ | ⟨t', z'⟩ | ⟨t', o'⟩
    · exact (shape_BC hP hc h' h).elim
    · obtain ⟨⟨a, b⟩, hz⟩ := z
      obtain ⟨⟨a', b'⟩, hz'⟩ := z'
      obtain ⟨ha, hb⟩ := D_bounds hP hz
      obtain ⟨ha', hb'⟩ := D_bounds hP hz'
      have h1 : w.2 = P.xC t b := h.1
      have h2 : ((∀ o, P.p o ≠ a) ∧ w.1 = P.xC t a) ∨ ∃ o, P.p o = a ∧ w.1 = P.xB o (c t) := h.2
      have h3 : w.2 = P.xC t' b' := h'.1
      have h4 : ((∀ o, P.p o ≠ a') ∧ w.1 = P.xC t' a') ∨ ∃ o, P.p o = a' ∧ w.1 = P.xB o (c t') := h'.2
      have hct := ((hc t).bounds hP).2.1
      have hct' := ((hc t').bounds hP).2.1
      obtain ⟨e1, e2⟩ := (xC_inj hP hb hb').1 (h1.symm.trans h3)
      have e3 : a = a' := by
        rcases h2 with ⟨_, h2⟩ | ⟨o, ho, h2⟩
        · rcases h4 with ⟨_, h4⟩ | ⟨o', _, h4⟩
          · exact ((xC_inj hP ha ha').1 (h2.symm.trans h4)).2
          · exact absurd (h4.symm.trans h2) (xB_ne_xC hP hct' ha)
        · rcases h4 with ⟨_, h4⟩ | ⟨o', ho', h4⟩
          · exact absurd (h2.symm.trans h4) (xB_ne_xC hP hct ha')
          · have e4 := ((xB_inj hP hct hct').1 (h2.symm.trans h4)).1
            rw [← ho, ← ho', e4]
      subst e1 e2 e3
      rfl
    · exact (shape_CZ hP hc h h').elim
  · rcases n' with ⟨o', z'⟩ | ⟨t', z'⟩ | ⟨t', o'⟩
    · exact (shape_BZ hP h' h).elim
    · exact (shape_CZ hP hc h' h).elim
    · have h1 : w.1 = P.xC t (P.p o) := h.1
      have h2 : w.1 = P.xC t' (P.p o') := h'.1
      obtain ⟨e1, e2⟩ := (xC_inj hP (hP.p_mem o) (hP.p_mem o')).1 (h1.symm.trans h2)
      have e3 := p_inj hP e2
      subst e1 e3
      rfl

/-- **Proposition 3.3, second part:** `|D(P')| ≥ (A + N) |D(P)| + A N`. -/
theorem card_D_step (hP : P.Good) :
    (Fintype.card P.O + Fintype.card P.N) * P.D.card + Fintype.card P.N * Fintype.card P.O ≤ P.step.D.card := by
  classical
  choose c hc using hP.h3
  choose w hw1 hw2 using exists_shape hP hc
  have h1 : Function.Injective fun n => (⟨w n, hw1 n⟩ : P.step.D) := by
    intro n n' e
    have e' : w n = w n' := congrArg Subtype.val e
    exact shape_inj hP hc (hw2 n) (by rw [e']; exact hw2 n')
  have h2 := Fintype.card_le_of_injective _ h1
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe] at h2
  have h3 : (Fintype.card P.O + Fintype.card P.N) * P.D.card
      = Fintype.card P.O * P.D.card + Fintype.card P.N * P.D.card := add_mul _ _ _
  omega

end RectangleCovers.Plan
