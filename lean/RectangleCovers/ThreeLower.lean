module

public import RectangleCovers.ThreeGaps
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # The lower bounds `θ ≥ n(3m+4)` and `α ≥ n(2m+4) + m` (Section 8.4) -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Three
variable {m n : ℕ}

/-! ## The cells lie in the region -/

/-- The ends belong to `S_{m,n}`. -/
theorem end_mem (hm : 1 ≤ m) {t : ℕ} (ht : t < n) (a : Arm) : endCell m t a ∈ S m n := by
  cases a
  · exact arm_subset ht .east (mem_east.2 (by omega))
  · exact arm_subset ht .west (mem_west.2 (by omega))
  · exact arm_subset ht .south (mem_south.2 (by omega))
  · exact arm_subset ht .north (mem_north.2 (by omega))

/-- The cells of the rings and the cells `w_j` belong to `S_{m,n}`. -/
theorem ring_mem {t : ℕ} (ht : t < n) {j : ℤ} (hj : 1 ≤ j ∧ j ≤ m) (c : Letter) : ringCell m t j c ∈ S m n := by
  cases c
  · exact five_subset ht hj.1 hj.2 .A (mem_A.2 (by simp only [cx, cy]; omega))
  · exact five_subset ht hj.1 hj.2 .A (mem_A.2 (by simp only [cx, cy]; omega))
  · exact five_subset ht hj.1 hj.2 .C (mem_C.2 (by simp only [cx, cy]; omega))
  · exact five_subset ht hj.1 hj.2 .C (mem_C.2 (by simp only [cx, cy]; omega))
  · exact five_subset ht hj.1 hj.2 .D (mem_D.2 (by simp only [cx, cy]; omega))
  · exact five_subset ht hj.1 hj.2 .C (mem_C.2 (by simp only [cx, cy]; omega))

/-! ## The lower bound for `θ`

A cluster is a single end or a ring. No rectangle in the region contains cells of two clusters (`cluster_apart`). For an
end one rectangle is needed, and for the five cells of a ring three. -/

/-- `p` is a cell of the cluster of the center `z_t`: the end of an arm, or one of the five cells of the ring `j`. -/
def Cluster (m t : ℕ) : Arm ⊕ Fin m → Cell → Prop
  | .inl a, p => p = endCell m t a
  | .inr j, p => ∃ c : Letter, c ≠ .w ∧ p = ringCell m t (J j) c

/-- how many rectangles are needed for the cells of a cluster -/
def need : Arm ⊕ Fin m → ℕ
  | .inl _ => 1
  | .inr _ => 3

/-- Cells of different clusters do not lie in a common rectangle. -/
theorem cluster_apart (hm : 1 ≤ m) {t k : ℕ} {a b : Arm ⊕ Fin m} (h : t ≠ k ∨ a ≠ b) {p q : Cell}
    (hp : Cluster m t a p) (hq : Cluster m k b q) : Apart (S m n) p q := by
  rcases a with a | i <;> rcases b with b | j
  · have hp' : p = endCell m t a := hp
    have hq' : q = endCell m k b := hq
    rw [hp', hq']
    exact end_end hm t k a b (h.imp id fun h1 e => h1 (congrArg _ e))
  · have hp' : p = endCell m t a := hp
    obtain ⟨c, _, rfl⟩ := hq
    rw [hp']
    exact end_ring hm t k a (J_bd j) c
  · have hq' : q = endCell m k b := hq
    obtain ⟨c, _, rfl⟩ := hp
    rw [hq']
    exact (end_ring hm k t b (J_bd i) c).symm
  · obtain ⟨c, hc, rfl⟩ := hp
    obtain ⟨c', hc', rfl⟩ := hq
    exact ring_ring hm (J_bd i) (J_bd j) (fun _ => hc) (fun _ => hc')
      (h.imp id fun h1 e => h1 (congrArg _ (J_inj e)))

/-- The clusters of one center need `3m + 4` rectangles. -/
theorem sum_need : ∑ a : Arm ⊕ Fin m, need a = 3 * m + 4 := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ a : Arm, need (Sum.inl a : Arm ⊕ Fin m) = (Finset.univ : Finset Arm).card * 1 :=
    Finset.sum_const_nat fun _ _ => rfl
  have h3 : ∑ j : Fin m, need (Sum.inr j : Arm ⊕ Fin m) = (Finset.univ : Finset (Fin m)).card * 3 :=
    Finset.sum_const_nat fun _ _ => rfl
  rw [Finset.card_univ, card_arm] at h1
  rw [Finset.card_univ, Fintype.card_fin] at h3
  rw [h1, h3]
  omega

/-- `θ(S_{m,n}) ≥ n(3m+4)`. For every cluster, take the rectangles of a cover that meet it. No rectangle is taken twice. -/
theorem theta_lower (hm : 1 ≤ m) : n * (3 * m + 4) ≤ theta (S m n) := by
  classical
  obtain ⟨Q, hQ, hS⟩ := unionOf_theta (S m n)
  generalize theta (S m n) = k at Q hQ hS ⊢
  -- the numbers of the rectangles that meet the cluster `g`
  let I : Fin n × (Arm ⊕ Fin m) → Finset (Fin k) := fun g =>
    Finset.univ.filter fun i => ∃ p, Cluster m g.1 g.2 p ∧ p ∈ Q i
  have mem : ∀ {g i}, i ∈ I g ↔ ∃ p, Cluster m g.1 g.2 p ∧ p ∈ Q i := by
    intro g i
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  have h1 : ∀ g ∈ (Finset.univ : Finset (Fin n × (Arm ⊕ Fin m))), need g.2 ≤ (I g).card := by
    rintro ⟨t, a | j⟩ _
    · obtain ⟨i, hi⟩ := (hS _).1 (end_mem hm t.2 a)
      exact Finset.card_pos.2 ⟨i, mem.2 ⟨_, rfl, hi⟩⟩
    · have hj := J_bd j
      have get : ∀ c : Letter, c ≠ .w → ∃ i, i ∈ I (t, .inr j) ∧ ringCell m t (J j) c ∈ Q i := by
        intro c hc
        obtain ⟨i, hi⟩ := (hS _).1 (ring_mem t.2 hj c)
        exact ⟨i, mem.2 ⟨_, ⟨c, hc, rfl⟩, hi⟩, hi⟩
      have ne : ∀ {c c' : Letter} {i i' : Fin k}, ringCell m t (J j) c ∈ Q i → ringCell m t (J j) c' ∈ Q i' →
          Apart (S m n) (ringCell m t (J j) c) (ringCell m t (J j) c') → i ≠ i' := by
        intro c c' i i' h2 h3 h4 e
        subst e
        exact h4 ⟨Q i, hQ i, h2, h3⟩
      obtain ⟨p, p1, p2⟩ := get .p (by decide)
      obtain ⟨q, q1, q2⟩ := get .q (by decide)
      obtain ⟨r, r1, r2⟩ := get .r (by decide)
      obtain ⟨u, u1, u2⟩ := get .u (by decide)
      obtain ⟨v, v1, v2⟩ := get .v (by decide)
      have pr : p ≠ r := ne p2 r2 (self_pr hm hj)
      have pu : p ≠ u := ne p2 u2 (self_pu hm hj)
      have qu : q ≠ u := ne q2 u2 (self_qu hm hj)
      have qv : q ≠ v := ne q2 v2 (self_qv hm hj)
      have rv : r ≠ v := ne r2 v2 (self_rv hm hj)
      show 3 ≤ (I (t, .inr j)).card
      refine Finset.two_lt_card.2 ?_
      by_cases e : r = u
      · subst e
        by_cases e2 : p = q
        · subst e2
          exact ⟨p, p1, r, r1, v, v1, pr, qv, rv⟩
        · exact ⟨p, p1, q, q1, r, r1, e2, pr, qu⟩
      · exact ⟨p, p1, r, r1, u, u1, pr, pu, e⟩
  have h2 : ∀ g ∈ (Finset.univ : Finset (Fin n × (Arm ⊕ Fin m))), ∀ g' ∈ (Finset.univ : Finset (Fin n × (Arm ⊕ Fin m))),
      g ≠ g' → Disjoint (I g) (I g') := by
    rintro ⟨t, a⟩ _ ⟨t', b⟩ _ hne
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    obtain ⟨p, hp, hp2⟩ := mem.1 hi
    obtain ⟨q, hq, hq2⟩ := mem.1 hi'
    refine cluster_apart (n := n) hm ?_ hp hq ⟨Q i, hQ i, hp2, hq2⟩
    by_contra hc
    obtain ⟨c1, c2⟩ := not_or.1 hc
    have e1 : t = t' := Fin.ext (not_not.1 c1)
    have e2 : a = b := not_not.1 c2
    exact hne (by rw [e1, e2])
  have h3 : ∑ g : Fin n × (Arm ⊕ Fin m), need g.2 = n * (3 * m + 4) := by
    rw [Fintype.sum_prod_type]
    have h4 : ∀ t : Fin n, ∑ a : Arm ⊕ Fin m, need ((t, a) : Fin n × (Arm ⊕ Fin m)).2 = 3 * m + 4 := fun _ => sum_need
    rw [Finset.sum_const_nat (m := 3 * m + 4) fun t _ => h4 t, Finset.card_univ, Fintype.card_fin]
  have h5 : (Finset.univ.biUnion I).card = ∑ g : Fin n × (Arm ⊕ Fin m), (I g).card :=
    Finset.card_biUnion fun g _ g' _ hne => h2 g (Finset.mem_univ g) g' (Finset.mem_univ g') hne
  have h6 : (Finset.univ.biUnion I).card ≤ k := by
    have h7 := Finset.card_le_univ (Finset.univ.biUnion I)
    rw [Fintype.card_fin] at h7
    exact h7
  rw [← h3]
  calc ∑ g : Fin n × (Arm ⊕ Fin m), need g.2 ≤ ∑ g : Fin n × (Arm ⊕ Fin m), (I g).card := Finset.sum_le_sum h1
    _ = (Finset.univ.biUnion I).card := h5.symm
    _ ≤ k := h6

/-! ## The lower bound for `α`

The antirectangle consists of all ends, the cells `q_j` and `v_j` of all rings, and the cells `w_j` of the last center. -/

/-- Names for the chosen cells: the ends, the cells `q_j` and `v_j`, and the cells `w_j` of the last center. -/
abbrev Pick (m n : ℕ) : Type := (Fin n × Arm) ⊕ (Fin n × Fin m × Bool) ⊕ Fin m

/-- the letters `q` and `v` -/
def qv : Bool → Letter
  | true => .q
  | false => .v

/-- the chosen cells -/
def pick (m n : ℕ) : Pick m n → Cell
  | .inl i => endCell m i.1 i.2
  | .inr (.inl i) => ringCell m i.1 (J i.2.1) (qv i.2.2)
  | .inr (.inr j) => ringCell m (n - 1) (J j) .w

theorem qv_ne (b : Bool) : qv b ≠ .w := by cases b <;> decide

/-- A chosen cell `q_i` or `v_i` and a cell `w_j` of the last center do not lie in a common rectangle. -/
theorem qv_w (hm : 1 ≤ m) {t : ℕ} (ht : t < n) (i j : Fin m) (b : Bool) :
    Apart (S m n) (ringCell m t (J i) (qv b)) (ringCell m (n - 1) (J j) .w) := by
  by_cases h : t ≠ n - 1 ∨ J i ≠ J j
  · exact ring_ring hm (J_bd i) (J_bd j) (fun _ => qv_ne b) (fun h1 => absurd h1 (by omega)) h
  · obtain ⟨h1, h2⟩ := not_or.1 h
    have e1 : t = n - 1 := not_not.1 h1
    have e2 : J i = J j := not_not.1 h2
    rw [e1, e2]
    cases b
    · exact self_vw hm (J_bd j)
    · exact self_qw hm (J_bd j)

/-- The chosen cells belong to `S_{m,n}`. -/
theorem pick_mem (hm : 1 ≤ m) (hn : 1 ≤ n) (i : Pick m n) : pick m n i ∈ S m n := by
  rcases i with ⟨t, a⟩ | ⟨t, j, b⟩ | j
  · exact end_mem hm t.2 a
  · exact ring_mem t.2 (J_bd j) (qv b)
  · exact ring_mem (by omega : n - 1 < n) (J_bd j) .w

/-- Two different chosen cells do not lie in a common rectangle. -/
theorem pick_apart (hm : 1 ≤ m) (i j : Pick m n) (h : i ≠ j) : Apart (S m n) (pick m n i) (pick m n j) := by
  rcases i with ⟨t, a⟩ | ⟨t, i, b⟩ | i <;> rcases j with ⟨k, a'⟩ | ⟨k, j, b'⟩ | j
  · refine end_end hm t k a a' ?_
    by_contra hc
    obtain ⟨c1, c2⟩ := not_or.1 hc
    have e1 : t = k := Fin.ext (not_not.1 c1)
    have e2 : a = a' := not_not.1 c2
    exact h (by rw [e1, e2])
  · exact end_ring hm t k a (J_bd j) (qv b')
  · exact end_ring hm t (n - 1) a (J_bd j) .w
  · exact (end_ring hm k t a' (J_bd i) (qv b)).symm
  · by_cases h1 : (t : ℕ) ≠ k ∨ J i ≠ J j
    · exact ring_ring hm (J_bd i) (J_bd j) (fun _ => qv_ne b) (fun _ => qv_ne b') h1
    · obtain ⟨c1, c2⟩ := not_or.1 h1
      have e1 : t = k := Fin.ext (not_not.1 c1)
      have e2 : i = j := J_inj (not_not.1 c2)
      subst e1
      subst e2
      cases b <;> cases b'
      · exact absurd rfl h
      · exact (self_qv hm (J_bd i)).symm
      · exact self_qv hm (J_bd i)
      · exact absurd rfl h
  · exact qv_w hm t.2 i j b
  · exact (end_ring hm k (n - 1) a' (J_bd i) .w).symm
  · exact (qv_w hm k.2 j i b').symm
  · refine ring_ring hm (J_bd i) (J_bd j) (fun h1 => absurd h1 (lt_irrefl _)) (fun h1 => absurd h1 (lt_irrefl _)) ?_
    right
    intro e
    exact h (by rw [J_inj e])

/-- `α(S_{m,n}) ≥ n(2m+4) + m` -/
theorem alpha_lower (hm : 1 ≤ m) (hn : 1 ≤ n) : n * (2 * m + 4) + m ≤ alpha (S m n) := by
  have h1 := card_le_alpha (pick m n) (pick_mem hm hn) (pick_apart hm)
  have h2 : Fintype.card (Pick m n) = n * (2 * m + 4) + m := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, card_arm, Fintype.card_bool]
    ring
  rw [← h2]
  exact h1

end RectangleCovers.Three
