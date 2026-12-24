module

public import RectangleCovers.Boxes
public import RectangleCovers.ThreeStatement
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The regions `S_{m,n}` (Section 8.1)

They are the regions of the paper, with the same coordinates. Let `s = 2m + 2`, and `a_j = 2j`, `b_j = s - 2j` for
`j = 1, ..., m`. The region `F` is the union of the four arms and of the rectangles `A_j`, `B_j`, `C_j`, `D_j`, `E_j`
around the missing cell `(0, 0)`. The region `S_{m,n}` is the union of the `n` translates of `F` with the centers
`z_t = (t s, t s)`, `t = 0, ..., n - 1`.

`mem_S` describes the cells of `S_{m,n}` without the numbers `j`, by a few linear inequalities. So the tactic `omega`
can decide for all `m` at once whether a cell belongs to the region. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Three

/-- The names of the four arms of a center. The rows are numbered downward, so `south` is the arm below the center. -/
inductive Arm | east | west | south | north
  deriving DecidableEq

/-- The names of the five rectangles with the same number `j`. -/
inductive Five | A | B | C | D | E
  deriving DecidableEq

instance : Fintype Arm := ⟨{Arm.east, Arm.west, Arm.south, Arm.north}, fun a => by cases a <;> decide⟩
instance : Fintype Five := ⟨{Five.A, Five.B, Five.C, Five.D, Five.E}, fun a => by cases a <;> decide⟩

theorem card_arm : Fintype.card Arm = 4 := rfl
theorem card_five : Fintype.card Five = 5 := rfl

/-- The arms of the center `(z, z)`. The arms to the right and downward have one more cell beyond their end. -/
def armBox (m z : ℤ) : Arm → Finset Cell
  | .east => box (z + 1) (z + (2 * m + 3)) z (z + 1)
  | .west => box (z - (2 * m + 1)) z z (z + 1)
  | .south => box z (z + 1) (z + 1) (z + (2 * m + 3))
  | .north => box z (z + 1) (z - (2 * m + 1)) z

/-- The rectangles `A_j`, `B_j`, `C_j`, `D_j`, `E_j` of the center `(z, z)`. -/
def fiveBox (m z j : ℤ) : Five → Finset Cell
  | .A => box (z - 2 * j) z (z - (2 * m + 2 - 2 * j)) (z + (2 * m + 2 - 2 * j))
  | .B => box (z - 2 * j) (z + (2 * j + 1)) (z + 1) (z + (2 * m + 2 - 2 * j))
  | .C => box (z + 1) (z + (2 * j + 1)) (z + 1) (z + (2 * m + 3 - 2 * j))
  | .D => box (z + 1) (z + 2 * j) (z - (2 * m + 2 - 2 * j)) (z + (2 * m + 3 - 2 * j))
  | .E => box (z - 2 * j) (z + 2 * j) (z - (2 * m + 2 - 2 * j)) z

/-- The numbers `j = 1, ..., m`, named by the elements `0, ..., m - 1` of `Fin m`. -/
def J {m : ℕ} (j : Fin m) : ℤ := ((j : ℕ) : ℤ) + 1

/-- Both coordinates of the center `z_t`. -/
def Z (m t : ℕ) : ℤ := (t : ℤ) * (2 * (m : ℤ) + 2)

/-- One of the `5 m + 4` rectangles of the center `(z, z)`: an arm, or one of the five rectangles with the number `j`. -/
def tile (m : ℕ) (z : ℤ) : Arm ⊕ Fin m × Five → Finset Cell
  | .inl a => armBox m z a
  | .inr p => fiveBox m z (J p.1) p.2

/-- The region `S_{m,n}`. That it is the one of the paper, word by word, is proved in `mem_S_paper` in
`RectangleCovers.ThreeFaithful`. -/
def S (m n : ℕ) : Finset Cell :=
  (Finset.univ : Finset (Fin n × (Arm ⊕ Fin m × Five))).biUnion fun i => tile m (Z m i.1) i.2

/-! ## The numbers `j` and the centers -/

theorem J_bd {m : ℕ} (j : Fin m) : 1 ≤ J j ∧ J j ≤ m := by
  have h := j.2
  unfold J
  omega

theorem exists_J {m : ℕ} {j : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ m) : ∃ i : Fin m, J i = j := by
  refine ⟨⟨(j - 1).toNat, by omega⟩, ?_⟩
  show (((j - 1).toNat : ℕ) : ℤ) + 1 = j
  omega

theorem J_inj {m : ℕ} {i j : Fin m} (h : J i = J j) : i = j := by
  unfold J at h
  exact Fin.ext (by omega)

theorem Z_succ (m t : ℕ) : Z m (t + 1) = Z m t + (2 * (m : ℤ) + 2) := by
  unfold Z
  push_cast
  ring

/-- Different centers are at least `s = 2m + 2` apart. -/
theorem Z_lt {m t k : ℕ} (h : t < k) : Z m t + (2 * (m : ℤ) + 2) ≤ Z m k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h1 : 0 ≤ (d : ℤ) * (2 * (m : ℤ) + 2) := by positivity
  have h2 : Z m (t + d + 1) = Z m t + (d : ℤ) * (2 * (m : ℤ) + 2) + (2 * (m : ℤ) + 2) := by
    unfold Z
    push_cast
    ring
  rw [h2]
  linarith

/-- The possible differences `D` of two centers: `0`, `s` or `-s`, or at least `2 s` in absolute value, where
`s = 2m + 2`. -/
def Off (m D : ℤ) : Prop :=
  D = 0 ∨ D = 2 * m + 2 ∨ D = -(2 * m + 2) ∨ 2 * (2 * m + 2) ≤ D ∨ D ≤ -(2 * (2 * m + 2))

/-- The difference of any two centers is of this kind. -/
theorem Z_off (m t k : ℕ) : Off m (Z m k - Z m t) := by
  unfold Off
  rcases lt_trichotomy t k with h | h | h
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h1 | h1
    · have e : Z m k = Z m t + (2 * (m : ℤ) + 2) := by rw [← h1]; exact Z_succ m t
      omega
    · have e := Z_succ m t
      have e2 : Z m (t + 1) + (2 * (m : ℤ) + 2) ≤ Z m k := Z_lt h1
      omega
  · subst h
    left
    omega
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h1 | h1
    · have e : Z m t = Z m k + (2 * (m : ℤ) + 2) := by rw [← h1]; exact Z_succ m k
      omega
    · have e := Z_succ m k
      have e2 : Z m (k + 1) + (2 * (m : ℤ) + 2) ≤ Z m t := Z_lt h1
      omega

/-! ## The cells of the rectangles -/

section Rules
variable {m z j x y : ℤ}

theorem mem_east : (x, y) ∈ armBox m z .east ↔ (z + 1 ≤ x ∧ x < z + (2 * m + 3)) ∧ (z ≤ y ∧ y < z + 1) := mem_box
theorem mem_west : (x, y) ∈ armBox m z .west ↔ (z - (2 * m + 1) ≤ x ∧ x < z) ∧ (z ≤ y ∧ y < z + 1) := mem_box
theorem mem_south : (x, y) ∈ armBox m z .south ↔ (z ≤ x ∧ x < z + 1) ∧ (z + 1 ≤ y ∧ y < z + (2 * m + 3)) := mem_box
theorem mem_north : (x, y) ∈ armBox m z .north ↔ (z ≤ x ∧ x < z + 1) ∧ (z - (2 * m + 1) ≤ y ∧ y < z) := mem_box

theorem mem_A : (x, y) ∈ fiveBox m z j .A ↔
    (z - 2 * j ≤ x ∧ x < z) ∧ (z - (2 * m + 2 - 2 * j) ≤ y ∧ y < z + (2 * m + 2 - 2 * j)) := mem_box
theorem mem_B : (x, y) ∈ fiveBox m z j .B ↔
    (z - 2 * j ≤ x ∧ x < z + (2 * j + 1)) ∧ (z + 1 ≤ y ∧ y < z + (2 * m + 2 - 2 * j)) := mem_box
theorem mem_C : (x, y) ∈ fiveBox m z j .C ↔
    (z + 1 ≤ x ∧ x < z + (2 * j + 1)) ∧ (z + 1 ≤ y ∧ y < z + (2 * m + 3 - 2 * j)) := mem_box
theorem mem_D : (x, y) ∈ fiveBox m z j .D ↔
    (z + 1 ≤ x ∧ x < z + 2 * j) ∧ (z - (2 * m + 2 - 2 * j) ≤ y ∧ y < z + (2 * m + 3 - 2 * j)) := mem_box
theorem mem_E : (x, y) ∈ fiveBox m z j .E ↔
    (z - 2 * j ≤ x ∧ x < z + 2 * j) ∧ (z - (2 * m + 2 - 2 * j) ≤ y ∧ y < z) := mem_box

/-- `(x, y)` is a cell of `F`. There is one condition for row 0 and one for column 0, where the arms lie, and one for each
of the four quadrants. For `x, y ≥ 1`, for example, some `j` with `x ≤ 2j` and `y ≤ s - 2j` exists if and only if half
of `x` and half of `y`, both rounded up, have a sum of at most `m + 1`. -/
def InF (m x y : ℤ) : Prop :=
  (y = 0 → x ≠ 0 ∧ -(2 * m + 1) ≤ x ∧ x ≤ 2 * m + 2) ∧
  (x = 0 → y ≠ 0 ∧ -(2 * m + 1) ≤ y ∧ y ≤ 2 * m + 2) ∧
  (1 ≤ x → 1 ≤ y → (x + 1) / 2 + (y + 1) / 2 ≤ m + 1) ∧
  (x ≤ -1 → y ≤ -1 → (1 - x) / 2 + (1 - y) / 2 ≤ m + 1) ∧
  (1 ≤ x → y ≤ -1 → (x + 2) / 2 + (1 - y) / 2 ≤ m + 1) ∧
  (x ≤ -1 → 1 ≤ y → (1 - x) / 2 + (y + 2) / 2 ≤ m + 1)

/-- The cells of the arms satisfy these conditions. -/
theorem inF_arm (hm : 1 ≤ m) (a : Arm) (h : (x, y) ∈ armBox m z a) : InF m (x - z) (y - z) := by
  cases a
  · have h' := mem_east.1 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h' := mem_west.1 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h' := mem_south.1 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h' := mem_north.1 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The cells of the rectangles `A_j`, ..., `E_j` satisfy these conditions. -/
theorem inF_five (h1 : 1 ≤ j) (h2 : j ≤ m) (c : Five) (h : (x, y) ∈ fiveBox m z j c) :
    InF m (x - z) (y - z) := by
  cases c
  · have h' := mem_A.1 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h' := mem_B.1 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h' := mem_C.1 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h' := mem_D.1 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h' := mem_E.1 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A cell that satisfies these conditions lies in an arm, or in one of the rectangles `A_j`, `C_j`, `D_j`. So these
rectangles cover `F`. -/
theorem cover_inF (h : InF m (x - z) (y - z)) : (∃ a, (x, y) ∈ armBox m z a) ∨
    ∃ j, (1 ≤ j ∧ j ≤ m) ∧ ∃ c, (c = Five.A ∨ c = Five.C ∨ c = Five.D) ∧ (x, y) ∈ fiveBox m z j c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases lt_trichotomy x z with hx | hx | hx
  · rcases lt_trichotomy y z with hy | hy | hy
    · have h := h4 (by omega) (by omega)
      exact Or.inr ⟨(1 - (x - z)) / 2, by omega, .A, Or.inl rfl, mem_A.2 (by omega)⟩
    · have h := h1 (by omega)
      exact Or.inl ⟨.west, mem_west.2 (by omega)⟩
    · have h := h6 (by omega) (by omega)
      exact Or.inr ⟨(1 - (x - z)) / 2, by omega, .A, Or.inl rfl, mem_A.2 (by omega)⟩
  · have h := h2 (by omega)
    rcases lt_trichotomy y z with hy | hy | hy
    · exact Or.inl ⟨.north, mem_north.2 (by omega)⟩
    · exact absurd (by omega : y - z = 0) h.1
    · exact Or.inl ⟨.south, mem_south.2 (by omega)⟩
  · rcases lt_trichotomy y z with hy | hy | hy
    · have h := h5 (by omega) (by omega)
      exact Or.inr ⟨(x - z + 2) / 2, by omega, .D, Or.inr (Or.inr rfl), mem_D.2 (by omega)⟩
    · have h := h1 (by omega)
      exact Or.inl ⟨.east, mem_east.2 (by omega)⟩
    · have h := h3 (by omega) (by omega)
      exact Or.inr ⟨(x - z + 1) / 2, by omega, .C, Or.inr (Or.inl rfl), mem_C.2 (by omega)⟩

end Rules

/-! ## The cells of the region -/

/-- A cell belongs to `S_{m,n}` if and only if it lies in one of the `5 m + 4` rectangles of a center. -/
theorem mem_S_tile {m n : ℕ} {p : Cell} :
    p ∈ S m n ↔ ∃ (t : Fin n) (i : Arm ⊕ Fin m × Five), p ∈ tile m (Z m t) i := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
    exact ⟨i.1, i.2, hi⟩
  · rintro ⟨t, i, hi⟩
    exact Finset.mem_biUnion.2 ⟨(t, i), Finset.mem_univ _, hi⟩

theorem tile_subset {m n : ℕ} (t : Fin n) (i : Arm ⊕ Fin m × Five) : tile m (Z m t) i ⊆ S m n :=
  fun _ hp => mem_S_tile.2 ⟨t, i, hp⟩

theorem arm_subset {m n t : ℕ} (ht : t < n) (a : Arm) : armBox m (Z m t) a ⊆ S m n :=
  tile_subset (⟨t, ht⟩ : Fin n) (.inl a)

theorem five_subset {m n t : ℕ} (ht : t < n) {j : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ m) (c : Five) :
    fiveBox m (Z m t) j c ⊆ S m n := by
  obtain ⟨i, rfl⟩ := exists_J h1 h2
  exact tile_subset (⟨t, ht⟩ : Fin n) (.inr (i, c))

/-- A cell belongs to `S_{m,n}` if and only if it lies in the translate of `F` to some center. -/
theorem mem_S {m n : ℕ} (hm : 1 ≤ m) {x y : ℤ} :
    (x, y) ∈ S m n ↔ ∃ t, t < n ∧ InF m (x - Z m t) (y - Z m t) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by omega
  constructor
  · intro h
    obtain ⟨t, i, hi⟩ := mem_S_tile.1 h
    refine ⟨t, t.2, ?_⟩
    rcases i with a | ⟨j, c⟩
    · exact inF_arm hm' a hi
    · exact inF_five (J_bd j).1 (J_bd j).2 c hi
  · rintro ⟨t, ht, h⟩
    rcases cover_inF h with ⟨a, ha⟩ | ⟨j, hj, c, _, hc⟩
    · exact arm_subset ht a ha
    · exact five_subset ht hj.1 hj.2 c hc

end RectangleCovers.Three
