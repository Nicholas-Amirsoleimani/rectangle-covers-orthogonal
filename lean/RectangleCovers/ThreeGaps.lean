module

public import RectangleCovers.ThreeBasic
public import RectangleCovers.ThreeRegion

/-! # Gaps (Lemmas 8.1 and 8.2)

The gaps of a center are certain cells outside the region, the same as in the paper. Two cells do not lie in a
common rectangle if the box that they span contains a gap (`apart_of_gap`). -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Three

/-! ## The gaps (Lemma 8.1)

In the lemmas called `out`, the coordinates are relative to a center `z_t`, and `D` is the difference between another
center and `z_t`. They say that the cell does not lie in the translate of `F` to this other center (or to `z_t`, for
`D = 0`). -/

/-- A cell that does not lie in any of these translates does not belong to `S_{m,n}`. -/
theorem notMem_S {m n t : ℕ} (hm : 1 ≤ m) {a b : ℤ} (h : ∀ D : ℤ, Off m D → ¬ InF m (a - D) (b - D)) :
    (Z m t + a, Z m t + b) ∉ S m n := by
  intro hS
  obtain ⟨k, _, hk⟩ := (mem_S hm).1 hS
  have e1 : Z m t + a - Z m k = a - (Z m k - Z m t) := by omega
  have e2 : Z m t + b - Z m k = b - (Z m k - Z m t) := by omega
  rw [e1, e2] at hk
  exact h _ (Z_off m t k) hk

section Gaps
variable {m : ℤ}

/-- (G1), the center itself -/
theorem out_O (hm : 1 ≤ m) (D : ℤ) (hD : Off m D) : ¬ InF m (0 - D) (0 - D) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hD with h | h | h | h | h <;> omega

/-- (G1), the cells `(x, y)` with odd `x, y ≥ 1` and `x + y = s` -/
theorem out_F (hm : 1 ≤ m) {k : ℤ} (hk : 0 ≤ k ∧ k ≤ m) (D : ℤ) (hD : Off m D) :
    ¬ InF m (2 * k + 1 - D) (2 * m + 1 - 2 * k - D) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hD with h | h | h | h | h <;> omega

/-- (G1), the cells `(-x, -y)` with odd `x, y ≥ 1` and `x + y = s` -/
theorem out_N (hm : 1 ≤ m) {k : ℤ} (hk : 0 ≤ k ∧ k ≤ m) (D : ℤ) (hD : Off m D) :
    ¬ InF m (-(2 * k + 1) - D) (-(2 * m + 1 - 2 * k) - D) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hD with h | h | h | h | h <;> omega

/-- (G2), the cells `g_k = (a_k, -(b_k - 1))` -/
theorem out_G (hm : 1 ≤ m) {k : ℤ} (hk : 1 ≤ k ∧ k ≤ m) (D : ℤ) (hD : Off m D) :
    ¬ InF m (2 * k - D) (-(2 * m + 1 - 2 * k) - D) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hD with h | h | h | h | h <;> omega

/-- (G2), the cells `g'_k = (-(a_k - 1), b_k)` -/
theorem out_G' (hm : 1 ≤ m) {k : ℤ} (hk : 1 ≤ k ∧ k ≤ m) (D : ℤ) (hD : Off m D) :
    ¬ InF m (-(2 * k - 1) - D) (2 * m + 2 - 2 * k - D) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hD with h | h | h | h | h <;> omega

/-- (G3), `(s - 1, -1)` -/
theorem out_1 (hm : 1 ≤ m) (D : ℤ) (hD : Off m D) : ¬ InF m (2 * m + 1 - D) (-1 - D) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hD with h | h | h | h | h <;> omega

/-- (G3), `(-(s - 1), 1)` -/
theorem out_2 (hm : 1 ≤ m) (D : ℤ) (hD : Off m D) : ¬ InF m (-(2 * m + 1) - D) (1 - D) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hD with h | h | h | h | h <;> omega

/-- (G3), `(1, -(s - 1))` -/
theorem out_3 (hm : 1 ≤ m) (D : ℤ) (hD : Off m D) : ¬ InF m (1 - D) (-(2 * m + 1) - D) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hD with h | h | h | h | h <;> omega

/-- (G3), `(-1, s - 1)` -/
theorem out_4 (hm : 1 ≤ m) (D : ℤ) (hD : Off m D) : ¬ InF m (-1 - D) (2 * m + 1 - D) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hD with h | h | h | h | h <;> omega

end Gaps

section Cells
variable {m n : ℕ} (hm : 1 ≤ m) (t : ℕ)
include hm

theorem gap_O : (Z m t + 0, Z m t + 0) ∉ S m n := notMem_S hm (out_O (by omega))
theorem gap_F {k : ℤ} (hk : 0 ≤ k ∧ k ≤ m) : (Z m t + (2 * k + 1), Z m t + (2 * m + 1 - 2 * k)) ∉ S m n :=
  notMem_S hm (out_F (by omega) hk)
theorem gap_N {k : ℤ} (hk : 0 ≤ k ∧ k ≤ m) : (Z m t + -(2 * k + 1), Z m t + -(2 * m + 1 - 2 * k)) ∉ S m n :=
  notMem_S hm (out_N (by omega) hk)
theorem gap_G {k : ℤ} (hk : 1 ≤ k ∧ k ≤ m) : (Z m t + 2 * k, Z m t + -(2 * m + 1 - 2 * k)) ∉ S m n :=
  notMem_S hm (out_G (by omega) hk)
theorem gap_G' {k : ℤ} (hk : 1 ≤ k ∧ k ≤ m) : (Z m t + -(2 * k - 1), Z m t + (2 * m + 2 - 2 * k)) ∉ S m n :=
  notMem_S hm (out_G' (by omega) hk)
theorem gap_1 : (Z m t + (2 * m + 1), Z m t + -1) ∉ S m n := notMem_S hm (out_1 (by omega))
theorem gap_2 : (Z m t + -(2 * m + 1), Z m t + 1) ∉ S m n := notMem_S hm (out_2 (by omega))
theorem gap_3 : (Z m t + 1, Z m t + -(2 * m + 1)) ∉ S m n := notMem_S hm (out_3 (by omega))
theorem gap_4 : (Z m t + -1, Z m t + (2 * m + 1)) ∉ S m n := notMem_S hm (out_4 (by omega))

end Cells

/-! ## The cells of the rings -/

/-- The names of the five cells `p_j`, `q_j`, `r_j`, `u_j`, `v_j` of the ring `j`, and `w` for the last cell
`w_j = (a_j, b_j)` of the rectangle `C_j`, which does not belong to the ring. -/
inductive Letter | p | q | r | u | v | w
  deriving DecidableEq

/-- The column of the cell, relative to its center. -/
def cx (j : ℤ) : Letter → ℤ
  | .p => -(2 * j - 1)
  | .q => -(2 * j - 1)
  | .r => 2 * j
  | .u => 2 * j - 1
  | .v => 2 * j - 1
  | .w => 2 * j

/-- The row of the cell, relative to its center. -/
def cy (m j : ℤ) : Letter → ℤ
  | .p => -(2 * m + 1 - 2 * j)
  | .q => 2 * m + 1 - 2 * j
  | .r => 2 * m + 1 - 2 * j
  | .u => 2 * m + 2 - 2 * j
  | .v => -(2 * m + 1 - 2 * j)
  | .w => 2 * m + 2 - 2 * j

/-- The cell with this letter and the number `j` of the center `z_t`. -/
def ringCell (m t : ℕ) (j : ℤ) (c : Letter) : Cell := (Z m t + cx j c, Z m t + cy m j c)

/-- These cells do not lie in the row or the column of their center, and their coordinates lie between `-(s - 2)` and
`s - 2`. -/
theorem cell_bd {m j : ℤ} (hj : 1 ≤ j ∧ j ≤ m) (c : Letter) :
    (cx j c ≠ 0 ∧ -(2 * m) ≤ cx j c ∧ cx j c ≤ 2 * m) ∧ (cy m j c ≠ 0 ∧ -(2 * m) ≤ cy m j c ∧ cy m j c ≤ 2 * m) := by
  cases c <;> simp only [cx, cy] <;> omega

section Rings
variable {m n t : ℕ} {i j : ℤ} (hm : 1 ≤ m)
include hm

/-- Lemma 8.2(c) for the rings `i < j` of the same center. The cells `w_i` and `w_j` are allowed as well. -/
theorem ring_same (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) (c c' : Letter) :
    Apart (S m n) (ringCell m t i c) (ringCell m t j c') := by
  have hO := gap_O (n := n) hm t
  have hF := gap_F (n := n) hm t (k := i) (by omega)
  have hN := gap_N (n := n) hm t (k := i) (by omega)
  have hG := gap_G (n := n) hm t (k := i) (by omega)
  have hG' := gap_G' (n := n) hm t (k := j) (by omega)
  cases c <;> cases c' <;> first
    | exact apart_of_gap hF (by simp only [cx]; omega) (by simp only [cy]; omega)
    | exact apart_of_gap hN (by simp only [cx]; omega) (by simp only [cy]; omega)
    | exact apart_of_gap hG (by simp only [cx]; omega) (by simp only [cy]; omega)
    | exact apart_of_gap hG' (by simp only [cx]; omega) (by simp only [cy]; omega)
    | exact apart_of_gap hO (by simp only [cx]; omega) (by simp only [cy]; omega)

/-- Lemma 8.2(c) for the ring `i` of `z_t` and the ring `j` of the next center. The second cell may be `w_j`. The
first one may not be `w_i`: this cell lies in two rectangles of the next center, see (8.2). -/
theorem ring_next (hi : 1 ≤ i ∧ i ≤ m) (hj : 1 ≤ j ∧ j ≤ m) {c : Letter} (hc : c ≠ .w) (c' : Letter) :
    Apart (S m n) (ringCell m t i c) (ringCell m (t + 1) j c') := by
  have e := Z_succ m t
  have hO := gap_O (n := n) hm t
  have hF := gap_F (n := n) hm t (k := i) (by omega)
  have hF1 := gap_F (n := n) hm t (k := i - 1) (by omega)
  have hH := gap_F (n := n) hm t (k := m - j) (by omega)
  have hH1 := gap_F (n := n) hm t (k := m + 1 - j) (by omega)
  have hG := gap_G (n := n) hm t (k := i) (by omega)
  have hG' := gap_G' (n := n) hm t (k := i) (by omega)
  rcases (by omega : i + j ≤ m ∨ (m : ℤ) + 1 ≤ i + j) with h | h <;> cases c <;> cases c' <;> first
    | exact absurd rfl hc
    | exact apart_of_gap hF (by simp only [cx]; omega) (by simp only [cy]; omega)
    | exact apart_of_gap hF1 (by simp only [cx]; omega) (by simp only [cy]; omega)
    | exact apart_of_gap hO (by simp only [cx]; omega) (by simp only [cy]; omega)
    | exact apart_of_gap hH (by simp only [cx]; omega) (by simp only [cy]; omega)
    | exact apart_of_gap hH1 (by simp only [cx]; omega) (by simp only [cy]; omega)
    | exact apart_of_gap hG (by simp only [cx]; omega) (by simp only [cy]; omega)
    | exact apart_of_gap hG' (by simp only [cx]; omega) (by simp only [cy]; omega)

/-- Lemma 8.2(c) for two centers that are not consecutive: the box contains the center after `z_t`. -/
theorem ring_far {k : ℕ} (h : t + 1 < k) (hi : 1 ≤ i ∧ i ≤ m) (hj : 1 ≤ j ∧ j ≤ m) (c c' : Letter) :
    Apart (S m n) (ringCell m t i c) (ringCell m k j c') := by
  have e := Z_succ m t
  have e2 := Z_lt (m := m) h
  have h1 := cell_bd hi c
  have h2 := cell_bd hj c'
  exact apart_of_gap (gap_O (n := n) hm (t + 1)) (by omega) (by omega)

/-- **Lemma 8.2(c).** Two cells of different rings do not lie in a common rectangle. The letter `w` is allowed
as well, if the other cell does not belong to a later center. -/
theorem ring_ring {k : ℕ} (hi : 1 ≤ i ∧ i ≤ m) (hj : 1 ≤ j ∧ j ≤ m) {c c' : Letter} (hc : t < k → c ≠ .w)
    (hc' : k < t → c' ≠ .w) (h : t ≠ k ∨ i ≠ j) : Apart (S m n) (ringCell m t i c) (ringCell m k j c') := by
  rcases lt_trichotomy t k with h1 | h1 | h1
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h2 | h2
    · subst h2
      exact ring_next hm hi hj (hc h1) c'
    · exact ring_far hm h2 hi hj c c'
  · subst h1
    rcases lt_trichotomy i j with h2 | h2 | h2
    · exact ring_same hm hi.1 h2 hj.2 c c'
    · exact absurd h2 (h.resolve_left fun e => e rfl)
    · exact (ring_same hm hj.1 h2 hi.2 c' c).symm
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h2 | h2
    · subst h2
      exact (ring_next hm hj hi (hc' h1) c).symm
    · exact (ring_far hm h2 hj hi c' c).symm

/-! **Lemma 8.2(b).** The five pairs of cells of a ring that are not neighbors in the cyclic order `p, q, r, u, v`, and
the two pairs `q, w` and `v, w`. -/

theorem self_pr (hi : 1 ≤ i ∧ i ≤ m) : Apart (S m n) (ringCell m t i .p) (ringCell m t i .r) :=
  apart_of_gap (gap_O (n := n) hm t) (by simp only [cx]; omega) (by simp only [cy]; omega)
theorem self_pu (hi : 1 ≤ i ∧ i ≤ m) : Apart (S m n) (ringCell m t i .p) (ringCell m t i .u) :=
  apart_of_gap (gap_O (n := n) hm t) (by simp only [cx]; omega) (by simp only [cy]; omega)
theorem self_qu (hi : 1 ≤ i ∧ i ≤ m) : Apart (S m n) (ringCell m t i .q) (ringCell m t i .u) :=
  apart_of_gap (gap_G' (n := n) hm t hi) (by simp only [cx]; omega) (by simp only [cy]; omega)
theorem self_qv (hi : 1 ≤ i ∧ i ≤ m) : Apart (S m n) (ringCell m t i .q) (ringCell m t i .v) :=
  apart_of_gap (gap_O (n := n) hm t) (by simp only [cx]; omega) (by simp only [cy]; omega)
theorem self_rv (hi : 1 ≤ i ∧ i ≤ m) : Apart (S m n) (ringCell m t i .r) (ringCell m t i .v) :=
  apart_of_gap (gap_G (n := n) hm t hi) (by simp only [cx]; omega) (by simp only [cy]; omega)
theorem self_qw (hi : 1 ≤ i ∧ i ≤ m) : Apart (S m n) (ringCell m t i .q) (ringCell m t i .w) :=
  apart_of_gap (gap_G' (n := n) hm t hi) (by simp only [cx]; omega) (by simp only [cy]; omega)
theorem self_vw (hi : 1 ≤ i ∧ i ≤ m) : Apart (S m n) (ringCell m t i .v) (ringCell m t i .w) :=
  apart_of_gap (gap_G (n := n) hm t hi) (by simp only [cx]; omega) (by simp only [cy]; omega)

end Rings

/-! ## The ends of the arms -/

/-- The ends of the arms of the center `z_t`. -/
def endCell (m t : ℕ) : Arm → Cell
  | .east => (Z m t + (2 * m + 1), Z m t)
  | .west => (Z m t + -(2 * m + 1), Z m t)
  | .south => (Z m t, Z m t + (2 * m + 1))
  | .north => (Z m t, Z m t + -(2 * m + 1))

section Ends
variable {m n : ℕ} (hm : 1 ≤ m) (t : ℕ) {x y : ℤ}
include hm

/-- The end of the arm to the right does not lie in a common rectangle with a cell outside the row of the center, nor with a
cell of this row that is not to the right of the center. The next three lemmas say the same for the other ends. -/
theorem east_apart (h : y ≠ Z m t ∨ x ≤ Z m t) : Apart (S m n) (Z m t + (2 * m + 1), Z m t) (x, y) := by
  rcases (by omega : Z m t < y ∨ y < Z m t ∨ (y = Z m t ∧ x ≤ Z m t)) with h1 | h1 | h1
  · exact apart_of_gap (gap_F (n := n) hm t (k := m) (by omega)) (by omega) (by omega)
  · exact apart_of_gap (gap_1 (n := n) hm t) (by omega) (by omega)
  · exact apart_of_gap (gap_O (n := n) hm t) (by omega) (by omega)

theorem west_apart (h : y ≠ Z m t ∨ Z m t ≤ x) : Apart (S m n) (Z m t + -(2 * m + 1), Z m t) (x, y) := by
  rcases (by omega : Z m t < y ∨ y < Z m t ∨ (y = Z m t ∧ Z m t ≤ x)) with h1 | h1 | h1
  · exact apart_of_gap (gap_2 (n := n) hm t) (by omega) (by omega)
  · exact apart_of_gap (gap_N (n := n) hm t (k := m) (by omega)) (by omega) (by omega)
  · exact apart_of_gap (gap_O (n := n) hm t) (by omega) (by omega)

theorem south_apart (h : x ≠ Z m t ∨ y ≤ Z m t) : Apart (S m n) (Z m t, Z m t + (2 * m + 1)) (x, y) := by
  rcases (by omega : Z m t < x ∨ x < Z m t ∨ (x = Z m t ∧ y ≤ Z m t)) with h1 | h1 | h1
  · exact apart_of_gap (gap_F (n := n) hm t (k := 0) (by omega)) (by omega) (by omega)
  · exact apart_of_gap (gap_4 (n := n) hm t) (by omega) (by omega)
  · exact apart_of_gap (gap_O (n := n) hm t) (by omega) (by omega)

theorem north_apart (h : x ≠ Z m t ∨ Z m t ≤ y) : Apart (S m n) (Z m t, Z m t + -(2 * m + 1)) (x, y) := by
  rcases (by omega : Z m t < x ∨ x < Z m t ∨ (x = Z m t ∧ Z m t ≤ y)) with h1 | h1 | h1
  · exact apart_of_gap (gap_3 (n := n) hm t) (by omega) (by omega)
  · exact apart_of_gap (gap_N (n := n) hm t (k := 0) (by omega)) (by omega) (by omega)
  · exact apart_of_gap (gap_O (n := n) hm t) (by omega) (by omega)

/-- **Lemma 8.2(a) for rings.** An end and a cell of a ring do not lie in a common rectangle. The cells `w_j` are allowed as
well. -/
theorem end_ring (k : ℕ) (a : Arm) {j : ℤ} (hj : 1 ≤ j ∧ j ≤ m) (c : Letter) :
    Apart (S m n) (endCell m t a) (ringCell m k j c) := by
  have h1 := cell_bd hj c
  have h2 := Z_off m t k
  unfold Off at h2
  cases a
  · exact east_apart hm t (Or.inl (by omega))
  · exact west_apart hm t (Or.inl (by omega))
  · exact south_apart hm t (Or.inl (by omega))
  · exact north_apart hm t (Or.inl (by omega))

/-- **Lemma 8.2(a) for ends.** Two different ends do not lie in a common rectangle. -/
theorem end_end (k : ℕ) (a b : Arm) (h : t ≠ k ∨ a ≠ b) : Apart (S m n) (endCell m t a) (endCell m k b) := by
  have h2 := Z_off m t k
  unfold Off at h2
  have h3 : t ≠ k → Z m t ≠ Z m k := by
    intro h4
    rcases Nat.lt_or_gt_of_ne h4 with h5 | h5
    · have h6 := Z_lt (m := m) h5
      omega
    · have h6 := Z_lt (m := m) h5
      omega
  cases a <;> cases b
  · exact east_apart hm t (Or.inl (h3 (h.resolve_right fun e => e rfl)).symm)
  · exact east_apart hm t (by omega)
  · exact east_apart hm t (by omega)
  · exact east_apart hm t (by omega)
  · exact west_apart hm t (by omega)
  · exact west_apart hm t (Or.inl (h3 (h.resolve_right fun e => e rfl)).symm)
  · exact west_apart hm t (by omega)
  · exact west_apart hm t (by omega)
  · exact south_apart hm t (by omega)
  · exact south_apart hm t (by omega)
  · exact south_apart hm t (Or.inl (h3 (h.resolve_right fun e => e rfl)).symm)
  · exact south_apart hm t (by omega)
  · exact north_apart hm t (by omega)
  · exact north_apart hm t (by omega)
  · exact north_apart hm t (by omega)
  · exact north_apart hm t (Or.inl (h3 (h.resolve_right fun e => e rfl)).symm)

end Ends

end RectangleCovers.Three
