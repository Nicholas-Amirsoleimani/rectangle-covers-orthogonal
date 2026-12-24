module

public import RectangleCovers.ThreeBasic
public import RectangleCovers.ThreeRegion
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # The upper bounds `θ ≤ n(3m+4)` and `α ≤ n(2m+4) + m` (Section 8.2) -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- A region that is covered by rectangles, one for each element of a finite type `ι`, is a union of `|ι|` rectangles. -/
theorem unionOf_family {ι : Type} [Fintype ι] {R : Finset Cell} (Q : ι → Finset Cell) (hQ : ∀ i, IsRect R (Q i))
    (h : ∀ p ∈ R, ∃ i, p ∈ Q i) : UnionOf (Fintype.card ι) R := by
  refine ⟨fun k => Q ((Fintype.equivFin ι).symm k), fun k => hQ _, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := h p hp
    refine ⟨Fintype.equivFin ι i, ?_⟩
    show p ∈ Q ((Fintype.equivFin ι).symm (Fintype.equivFin ι i))
    rw [Equiv.symm_apply_apply]
    exact hi
  · rintro ⟨k, hk⟩
    obtain ⟨a, b, c, d, _, _, _, hs⟩ := hQ ((Fintype.equivFin ι).symm k)
    exact hs hk

namespace Three
variable {m n : ℕ}

/-- The arms are rectangles in `S_{m,n}`. -/
theorem isRect_arm (hm : 1 ≤ m) {t : ℕ} (ht : t < n) (a : Arm) : IsRect (S m n) (armBox m (Z m t) a) := by
  have hs := arm_subset (m := m) ht a
  cases a
  · exact ⟨_, _, _, _, by omega, by omega, rfl, hs⟩
  · exact ⟨_, _, _, _, by omega, by omega, rfl, hs⟩
  · exact ⟨_, _, _, _, by omega, by omega, rfl, hs⟩
  · exact ⟨_, _, _, _, by omega, by omega, rfl, hs⟩

/-- The rectangles `A_j`, ..., `E_j` are rectangles in `S_{m,n}`. -/
theorem isRect_five {t : ℕ} (ht : t < n) {j : ℤ} (hj : 1 ≤ j ∧ j ≤ m) (c : Five) :
    IsRect (S m n) (fiveBox m (Z m t) j c) := by
  have hs := five_subset ht hj.1 hj.2 c
  cases c
  · exact ⟨_, _, _, _, by omega, by omega, rfl, hs⟩
  · exact ⟨_, _, _, _, by omega, by omega, rfl, hs⟩
  · exact ⟨_, _, _, _, by omega, by omega, rfl, hs⟩
  · exact ⟨_, _, _, _, by omega, by omega, rfl, hs⟩
  · exact ⟨_, _, _, _, by omega, by omega, rfl, hs⟩

/-! ## The cover: the arms and `A_j`, `C_j`, `D_j` -/

/-- the letters `A`, `C`, `D` -/
def three : Fin 3 → Five
  | 0 => .A
  | 1 => .C
  | 2 => .D

/-- `θ(S_{m,n}) ≤ n(3m+4)` -/
theorem theta_upper (hm : 1 ≤ m) : theta (S m n) ≤ n * (3 * m + 4) := by
  have h1 : UnionOf (Fintype.card (Fin n × (Arm ⊕ Fin m × Fin 3))) (S m n) := by
    refine unionOf_family (fun i => tile m (Z m i.1) (i.2.map id fun p => (p.1, three p.2))) ?_ ?_
    · rintro ⟨t, a | ⟨j, c⟩⟩
      · exact isRect_arm hm t.2 a
      · exact isRect_five t.2 (J_bd j) (three c)
    · rintro ⟨x, y⟩ hp
      obtain ⟨t, ht, h⟩ := (mem_S hm).1 hp
      rcases cover_inF h with ⟨a, ha⟩ | ⟨j, hj, c, hc, h2⟩
      · exact ⟨(⟨t, ht⟩, .inl a), ha⟩
      · obtain ⟨i, rfl⟩ := exists_J hj.1 hj.2
        rcases hc with rfl | rfl | rfl
        · exact ⟨(⟨t, ht⟩, .inr (i, 0)), h2⟩
        · exact ⟨(⟨t, ht⟩, .inr (i, 1)), h2⟩
        · exact ⟨(⟨t, ht⟩, .inr (i, 2)), h2⟩
  have h2 : Fintype.card (Fin n × (Arm ⊕ Fin m × Fin 3)) = n * (3 * m + 4) := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      card_arm]
    ring
  rw [← h2]
  exact theta_le h1

/-! ## The upper bound for `α`

Every cell of the region lies in an arm, or in two of the five rectangles with the same number `j` of a center, or it is
one of the `m` cells `(a_j, b_j)` of the last center (`certificate`). An antirectangle has at most one cell in every
arm, at most two cells that lie in two of five such rectangles (`twice_card`), and at most `m` cells of the last kind. -/

/-- The cell `(a_j, b_j)` of the center `z_t`, the last cell of the rectangle `C_j`. -/
def lastCell (m t : ℕ) (j : ℤ) : Cell := (Z m t + 2 * j, Z m t + (2 * m + 2 - 2 * j))

/-- The cell `p` lies in two of the rectangles `A_j`, ..., `E_j` of the center `z_t`. (The set `W_j` of the paper.) -/
def Twice (m t : ℕ) (j : ℤ) (p : Cell) : Prop :=
  ∃ c d, c ≠ d ∧ p ∈ fiveBox m (Z m t) j c ∧ p ∈ fiveBox m (Z m t) j d

/-- Every cell of the region is of one of the three kinds. -/
theorem certificate (hm : 1 ≤ m) {p : Cell} (hp : p ∈ S m n) :
    (∃ t, t < n ∧ ∃ a, p ∈ armBox m (Z m t) a) ∨ (∃ t, t < n ∧ ∃ j : ℤ, (1 ≤ j ∧ j ≤ m) ∧ Twice m t j p) ∨
    ∃ t, t + 1 = n ∧ ∃ j : ℤ, (1 ≤ j ∧ j ≤ m) ∧ p = lastCell m t j := by
  obtain ⟨x, y⟩ := p
  obtain ⟨t, ht, h⟩ := (mem_S hm).1 hp
  rcases cover_inF h with h1 | ⟨j, hj, c, hc, h2⟩
  · exact Or.inl ⟨t, ht, h1⟩
  · by_cases h0 : x = Z m t ∨ y = Z m t
    · -- in the row or the column of the center
      left
      refine ⟨t, ht, ?_⟩
      obtain ⟨g1, g2, _⟩ := h
      rcases h0 with h0 | h0
      · have g := g2 (by omega)
        rcases lt_or_gt_of_ne g.1 with g3 | g3
        · exact ⟨.north, mem_north.2 (by omega)⟩
        · exact ⟨.south, mem_south.2 (by omega)⟩
      · have g := g1 (by omega)
        rcases lt_or_gt_of_ne g.1 with g3 | g3
        · exact ⟨.west, mem_west.2 (by omega)⟩
        · exact ⟨.east, mem_east.2 (by omega)⟩
    · right
      rcases hc with rfl | rfl | rfl
      · -- in `A_j`
        have h3 := mem_A.1 h2
        left
        refine ⟨t, ht, j, hj, ?_⟩
        rcases lt_trichotomy y (Z m t) with h4 | h4 | h4
        · exact ⟨.A, .E, by decide, h2, mem_E.2 (by omega)⟩
        · exact absurd (Or.inr h4) h0
        · exact ⟨.A, .B, by decide, h2, mem_B.2 (by omega)⟩
      · -- in `C_j`; the cell `(a_j, b_j)` lies in `A` and `E` of the next center, if there is one
        have h3 := mem_C.1 h2
        by_cases h4 : y < Z m t + (2 * m + 2 - 2 * j)
        · exact Or.inl ⟨t, ht, j, hj, .C, .B, by decide, h2, mem_B.2 (by omega)⟩
        by_cases h5 : x < Z m t + 2 * j
        · exact Or.inl ⟨t, ht, j, hj, .C, .D, by decide, h2, mem_D.2 (by omega)⟩
        have e1 : x = Z m t + 2 * j := by omega
        have e2 : y = Z m t + (2 * m + 2 - 2 * j) := by omega
        by_cases h6 : t + 1 = n
        · right
          refine ⟨t, h6, j, hj, ?_⟩
          rw [e1, e2]
          rfl
        · left
          have e := Z_succ m t
          exact ⟨t + 1, by omega, m + 1 - j, by omega, .A, .E, by decide, mem_A.2 (by omega), mem_E.2 (by omega)⟩
      · -- in `D_j`
        have h3 := mem_D.1 h2
        left
        refine ⟨t, ht, j, hj, ?_⟩
        rcases lt_trichotomy y (Z m t) with h4 | h4 | h4
        · exact ⟨.D, .E, by decide, h2, mem_E.2 (by omega)⟩
        · exact absurd (Or.inr h4) h0
        · exact ⟨.D, .C, by decide, h2, mem_C.2 (by omega)⟩

/-- An antirectangle has at most two cells that lie in two of the rectangles `A_j`, ..., `E_j`: each of the five rectangles
contains at most one of these cells, so their number is at most `5/2`. -/
theorem twice_card {A B : Finset Cell} (hA : IsAnti (S m n) A) (hB : B ⊆ A) {t : ℕ} (ht : t < n) {j : ℤ}
    (hj : 1 ≤ j ∧ j ≤ m) (h : ∀ p ∈ B, Twice m t j p) : B.card ≤ 2 := by
  classical
  let T : Cell → Finset Five := fun p => Finset.univ.filter fun c => p ∈ fiveBox m (Z m t) j c
  have h1 : ∀ p ∈ B, 2 ≤ (T p).card := by
    intro p hp
    obtain ⟨c, d, hcd, hc, hd⟩ := h p hp
    exact Finset.one_lt_card.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩, d,
      Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩, hcd⟩
  have h2 : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → Disjoint (T p) (T q) := by
    intro p hp q hq hne
    refine Finset.disjoint_left.2 fun c hc hc' => ?_
    exact hA.2 p (hB hp) q (hB hq) hne
      ⟨_, isRect_five ht hj c, (Finset.mem_filter.1 hc).2, (Finset.mem_filter.1 hc').2⟩
  have h3 : (B.biUnion T).card = ∑ p ∈ B, (T p).card :=
    Finset.card_biUnion fun p hp q hq hne => h2 p hp q hq hne
  have h4 : ∑ _p ∈ B, 2 = B.card * 2 := Finset.sum_const_nat fun _ _ => rfl
  have h5 : ∑ _p ∈ B, 2 ≤ ∑ p ∈ B, (T p).card := Finset.sum_le_sum h1
  have h6 : (B.biUnion T).card ≤ Fintype.card Five := Finset.card_le_univ _
  rw [card_five] at h6
  omega

/-- `α(S_{m,n}) ≤ n(2m+4) + m` -/
theorem alpha_upper (hm : 1 ≤ m) (hn : 1 ≤ n) : alpha (S m n) ≤ n * (2 * m + 4) + m := by
  classical
  refine alpha_le fun A hA => ?_
  let arms : Finset Cell :=
    (Finset.univ : Finset (Fin n × Arm)).biUnion fun i => A.filter fun p => p ∈ armBox m (Z m i.1) i.2
  let rings : Finset Cell :=
    (Finset.univ : Finset (Fin n × Fin m)).biUnion fun i => A.filter fun p => Twice m i.1 (J i.2) p
  let last : Finset Cell := (Finset.univ : Finset (Fin m)).image fun j => lastCell m (n - 1) (J j)
  have h1 : A ⊆ arms ∪ rings ∪ last := by
    intro p hp
    rcases certificate hm (hA.1 hp) with ⟨t, ht, a, h⟩ | ⟨t, ht, j, hj, h⟩ | ⟨t, ht, j, hj, h⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨(⟨t, ht⟩, a), Finset.mem_univ _, Finset.mem_filter.2 ⟨hp, h⟩⟩))
    · obtain ⟨i, rfl⟩ := exists_J hj.1 hj.2
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨(⟨t, ht⟩, i), Finset.mem_univ _, Finset.mem_filter.2 ⟨hp, h⟩⟩))
    · obtain ⟨i, rfl⟩ := exists_J hj.1 hj.2
      have e : t = n - 1 := by omega
      subst e
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h.symm⟩)
  have h2 : arms.card ≤ (Finset.univ : Finset (Fin n × Arm)).card * 1 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => ?_
    refine hA.card_rect (isRect_arm hm i.1.2 i.2) (Finset.filter_subset _ _) ?_
    intro p hp
    exact (Finset.mem_filter.1 hp).2
  have h3 : rings.card ≤ (Finset.univ : Finset (Fin n × Fin m)).card * 2 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => ?_
    refine twice_card hA (Finset.filter_subset _ _) i.1.2 (J_bd i.2) ?_
    intro p hp
    exact (Finset.mem_filter.1 hp).2
  have h4 : last.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_arm] at h2
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h3
  rw [Finset.card_univ, Fintype.card_fin] at h4
  have h5 : A.card ≤ arms.card + rings.card + last.card :=
    (Finset.card_le_card h1).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h6 : n * (2 * m + 4) + m = n * 4 * 1 + n * m * 2 + m := by ring
  rw [h6]
  omega

end Three

end RectangleCovers
