module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Card

/-! # Covering orthogonal polygons with rectangles: the statements

This file contains everything that is needed to read the theorems of the paper "Covering orthogonal polygons with
rectangles" that are proved here: Theorems 1.1, 5.1, 6.3 and 1.3 and Lemma 6.2, and one consequence of each of
Theorems 1.1, 5.1 and 1.3. All regions that the theorems give are connected and have no corner contacts. Such a
region is the same thing as an orthogonal polygon with holes on the grid whose boundary consists of pairwise disjoint
simple polygons. (This remark is not a part of the formal proof; the theorems are about sets of cells.)

*Theorems 1.1 and 5.1.* In 1989 Franzblau conjectured that the heuristic Partition/Extend, which covers an
orthogonal polygon with rectangles, never yields more than a constant times the smallest possible number `θ` of
rectangles. This is false: the ratio is unbounded. It stays unbounded if the heuristic is used twice, on the region
and on the region with rows and columns exchanged, and the better one of the two covers is taken.

*Lemma 6.2 and Theorem 6.3.* The heuristic can be followed by a second step: rectangles that are covered by other
ones are deleted, one at a time and as long as possible. There are two rules. Rule (i): a rectangle can be deleted if
it is contained in the union of the other rectangles that are still present. Rule (ii), the one that Franzblau
suggested: a rectangle can be deleted if it is contained in the union of the narrower rectangles that are still
present. The lemma says that the result is the same for both rules and for every order of the deletions. The theorem
says that the ratio is still unbounded, even if the better one of the two directions is taken.

*Theorem 1.3.* Let `α` be the largest number of cells of a region such that no two of them lie in a common
rectangle in the region. Clearly `α ≤ θ`. Erdős asked whether `θ/α` is bounded. This question is open, and it is not
answered here. The theorem gives regions for which `θ/α` is arbitrarily close to `3/2`.

The definitions are those of `Statement.lean`, `BothStatement.lean`, `DelStatement.lean` and `ThreeStatement.lean` in
the folder `RectangleCovers`. The `sorry`s below are deliberate; the theorems are proved in `Solution.lean`. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- A cell is a unit square of the grid. The cell `(x, y)` lies in column `x` and row `y`; the rows are
numbered downward. A region is a finite nonempty set of cells: a `Finset Cell`, with `R.Nonempty` as a
part of the theorems. -/
abbrev Cell := ℤ × ℤ

/-- The set of cells `[a, b) × [c, d)`: columns `a, ..., b - 1` and rows `c, ..., d - 1`. -/
def box (a b c d : ℤ) : Finset Cell := Finset.Ico a b ×ˢ Finset.Ico c d

/-- `Q` is a rectangle in `R`: it has the form `[a, b) × [c, d)` with `a < b` and `c < d`, and it is contained
in `R`. -/
def IsRect (R Q : Finset Cell) : Prop := ∃ a b c d, a < b ∧ c < d ∧ Q = box a b c d ∧ Q ⊆ R

/-- `R` is the union of `k` rectangles in `R`. They need not be different. -/
def UnionOf (k : ℕ) (R : Finset Cell) : Prop :=
  ∃ Q : Fin k → Finset Cell, (∀ i, IsRect R (Q i)) ∧ ∀ p, p ∈ R ↔ ∃ i, p ∈ Q i

/-- `θ(R)`: the smallest number of rectangles in `R` whose union is `R`. (There is such a number for every
`R`, so the infimum is a minimum: `unionOf_theta` and `theta_le` in `RectangleCovers.Boxes`.) -/
def theta (R : Finset Cell) : ℕ := sInf {k | UnionOf k R}

/-- The cells `p` and `q` share a side. -/
def NextTo (p q : Cell) : Prop :=
  (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1)) ∨ (p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1))

/-- `R` is connected: any two cells of `R` are joined by a path of cells of `R` in which consecutive cells
share a side. -/
def Connected (R : Finset Cell) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, Relation.ReflTransGen (fun u v => u ∈ R ∧ v ∈ R ∧ NextTo u v) p q

/-- `R` has no corner contacts: nowhere do two cells of `R` share only a corner while the other two cells at
this corner do not belong to `R`. -/
def NoCornerContact (R : Finset Cell) : Prop :=
  ∀ x y, ¬ ((x, y) ∈ R ∧ (x + 1, y + 1) ∈ R ∧ (x + 1, y) ∉ R ∧ (x, y + 1) ∉ R) ∧
    ¬ ((x + 1, y) ∈ R ∧ (x, y + 1) ∈ R ∧ (x, y) ∉ R ∧ (x + 1, y + 1) ∉ R)

/-! ## Partition/Extend

The heuristic is written down step by step as in Section 1.2. `RectangleCovers.Faithful` proves that the
definitions mean what they should: a side is `Cut` if and only if it lies on a chord from a reflex corner
(`cut_iff_onChord`), a `piece` is a rectangle, and `extend` makes it as high as possible (`heuristic`). -/

/-- *Partition.* The common side of the cells `(x, y)` and `(x, y + 1)` is cut, that is, it lies on a
horizontal chord from a reflex corner. In detail: for some column `u`, the line between the two rows runs
inside `R` from column `x` to column `u`, and in one of the two columns next to `u`, exactly one of the two
cells belongs to `R`. -/
def Cut (R : Finset Cell) (x y : ℤ) : Prop :=
  ∃ u, (∀ z ∈ Finset.uIcc x u, (z, y) ∈ R ∧ (z, y + 1) ∈ R) ∧
    (¬ ((u - 1, y) ∈ R ↔ (u - 1, y + 1) ∈ R) ∨ ¬ ((u + 1, y) ∈ R ↔ (u + 1, y + 1) ∈ R))

/-- Two cells of `R` that share a side which is not cut. (Vertical sides are never cut.) -/
def Linked (R : Finset Cell) (p q : Cell) : Prop :=
  p ∈ R ∧ q ∈ R ∧ NextTo p q ∧ (p.1 = q.1 → ¬ Cut R p.1 (min p.2 q.2))

/-- The rectangle of the partition that contains the cell `p` of `R`: all cells that can be reached from `p`
through sides that are not cut. -/
def piece (R : Finset Cell) (p : Cell) : Set Cell := {q | Relation.ReflTransGen (Linked R) p q}

/-- *Extend.* The set `S`, extended upward and downward in `R` as far as possible: the cells `(x, y)` for
which `x` is a column of `S` and, for some row `z` of `S`, every row from `z` to `y` belongs to `R` in all
columns of `S`. -/
def extend (R : Finset Cell) (S : Set Cell) : Set Cell :=
  {q | (∃ p ∈ S, p.1 = q.1) ∧ ∃ p ∈ S, ∀ y ∈ Finset.uIcc p.2 q.2, ∀ p' ∈ S, (p'.1, y) ∈ R}

open Classical in
/-- The rectangles that Partition/Extend yields. They form a set, so repeated rectangles count only once. -/
def partitionExtend (R : Finset Cell) : Finset (Set Cell) := R.image fun p => extend R (piece R p)

/-- `p̄(R)`: the number of rectangles that Partition/Extend yields. -/
def pBar (R : Finset Cell) : ℕ := (partitionExtend R).card

/-! ## Theorem 1.1 -/

/-- The harmonic number `H n = 1 + 1/2 + ... + 1/n`, with `H 0 = 0`. -/
def H (n : ℕ) : ℚ := ∑ j ∈ Finset.range n, 1 / ((j : ℚ) + 1)

/-- **Theorem 1.1.** For every `m` there is a connected region without corner contacts that is a union of
`k ≤ 2^(2^m)` rectangles and satisfies `p̄ ≥ (1 + H (m + 1) / 2) * k`. -/
def Growth : Prop :=
  ∀ m : ℕ, ∃ (R : Finset Cell) (k : ℕ), R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧
    UnionOf k R ∧ k ≤ 2 ^ 2 ^ m ∧ (1 + H (m + 1) / 2) * (k : ℚ) ≤ (pBar R : ℚ)

/-- **No constant factor is possible.** For every `c` there is a connected region without corner contacts for
which `p̄ > c * θ`. -/
def Unbounded : Prop :=
  ∀ c : ℕ, ∃ R : Finset Cell, R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧ c * theta R < pBar R

/-! ## Both directions -/

/-- The region `R` with rows and columns exchanged. So `pBar (transpose R)` is the number `p̄'(R)` of the paper:
what Partition/Extend yields if it is used with rows and columns exchanged. -/
def transpose (R : Finset Cell) : Finset Cell := R.image fun p => (p.2, p.1)

/-- **Theorem 5.1.** For every `m` there is a connected region without corner contacts such that both `p̄` and
`p̄'` are at least `2/5 * (1 + H (m + 1) / 2) * θ`. -/
def BothGrowth : Prop :=
  ∀ m : ℕ, ∃ R : Finset Cell, R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧
    2 / 5 * (1 + H (m + 1) / 2) * (theta R : ℚ) ≤ min (pBar R : ℚ) (pBar (transpose R) : ℚ)

/-- **No constant factor is possible, even if the better one of the two covers is taken.** For every `c` there
is a connected region without corner contacts for which both `p̄` and `p̄'` are larger than `c * θ`. -/
def BothUnbounded : Prop :=
  ∀ c : ℕ, ∃ R : Finset Cell, R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧
    c * theta R < min (pBar R) (pBar (transpose R))

/-! ## Deleting covered rectangles: private cells and the number `p*` -/

/-- The cell `p` is private: exactly one of the rectangles that Partition/Extend yields contains it. (The paper
calls these rectangles the extended runs of `R`.) -/
def Private (R : Finset Cell) (p : Cell) : Prop := ∃! Q, Q ∈ partitionExtend R ∧ p ∈ Q

open Classical in
/-- The extended runs of `R` that contain a private cell. -/
def withPrivate (R : Finset Cell) : Finset (Set Cell) :=
  (partitionExtend R).filter fun Q => ∃ p ∈ Q, Private R p

/-- `p*(R)`: the number of extended runs that contain a private cell. So `pStar (transpose R)` is this number with
rows and columns exchanged. -/
def pStar (R : Finset Cell) : ℕ := (withPrivate R).card

/-! ## The two rules for deleting rectangles

One step deletes one rectangle. `F` is the set of the rectangles that are present before the step, and `F'` is the
set of those that are present after it. -/

/-- The width of a rectangle: the number of its columns. (It is finite, so `ncard` counts the columns.) -/
def width (Q : Set Cell) : ℕ := (Prod.fst '' Q).ncard

open Classical in
/-- **Rule (i).** A rectangle `Q` can be deleted if it is contained in the union of the other rectangles that are
still present. -/
def DeleteCovered (F F' : Finset (Set Cell)) : Prop :=
  ∃ Q ∈ F, (∀ p ∈ Q, ∃ Q' ∈ F, Q' ≠ Q ∧ p ∈ Q') ∧ F' = F.erase Q

open Classical in
/-- **Rule (ii)**, the one that Franzblau suggested. A rectangle `Q` can be deleted if it is contained in the
union of the narrower rectangles that are still present. -/
def DeleteNarrower (F F' : Finset (Set Cell)) : Prop :=
  ∃ Q ∈ F, (∀ p ∈ Q, ∃ Q' ∈ F, width Q' < width Q ∧ p ∈ Q') ∧ F' = F.erase Q

/-- Rectangles are deleted one at a time and as long as possible: some sequence of steps according to the rule
leads from `F` to `F'`, and no further step is possible from `F'`. -/
def Remains (rule : Finset (Set Cell) → Finset (Set Cell) → Prop) (F F' : Finset (Set Cell)) : Prop :=
  Relation.ReflTransGen rule F F' ∧ ∀ F'', ¬ rule F' F''

/-- `F` can remain if one starts with all rectangles that Partition/Extend yields and deletes rectangles as long
as possible, all of them according to rule (i) or all of them according to rule (ii), in some order. -/
def LeftOver (R : Finset Cell) (F : Finset (Set Cell)) : Prop :=
  Remains DeleteCovered (partitionExtend R) F ∨ Remains DeleteNarrower (partitionExtend R) F

/-- **Lemma 6.2.** For both rules and for every order of the deletions, the remaining rectangles are exactly the
extended runs that contain a private cell. (`↔` says that this set can remain and that no other set can.) They
cover `R`, and they are contained in every set `F` of extended runs that covers `R`. -/
def OrderIrrelevant : Prop :=
  ∀ R : Finset Cell,
    (∀ F : Finset (Set Cell), (Remains DeleteCovered (partitionExtend R) F ↔ F = withPrivate R) ∧
      (Remains DeleteNarrower (partitionExtend R) F ↔ F = withPrivate R)) ∧
    (∀ p ∈ R, ∃ Q ∈ withPrivate R, p ∈ Q) ∧
    ∀ F ⊆ partitionExtend R, (∀ p ∈ R, ∃ Q ∈ F, p ∈ Q) → withPrivate R ⊆ F

/-- **Theorem 6.3.** For every `c` there is a connected region without corner contacts for which more than `c * θ`
rectangles remain, no matter which of the two rules is used, in which order the rectangles are deleted, and
whether rows and columns are exchanged before. The last line is the formula of the paper: `p*(R)`, and also this
number with rows and columns exchanged, is larger than `c * θ`. -/
def Deletion : Prop :=
  ∀ c : ℕ, ∃ R : Finset Cell, R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧
    (∀ F, LeftOver R F ∨ LeftOver (transpose R) F → c * theta R < F.card) ∧
    c * theta R < min (pStar R) (pStar (transpose R))

/-! ## Covers and antirectangles -/

/-- `A` is an antirectangle of `R`: a set of cells of `R` no two of which lie in a common rectangle in `R`. -/
def IsAnti (R A : Finset Cell) : Prop :=
  A ⊆ R ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ Q, IsRect R Q ∧ p ∈ Q ∧ q ∈ Q

/-- `α(R)`: the largest number of cells of an antirectangle of `R`. (No antirectangle has more cells than `R`, so
the supremum is a maximum: `exists_anti` and `le_alpha` in `RectangleCovers.ThreeBasic`.) -/
def alpha (R : Finset Cell) : ℕ := sSup {k | ∃ A, IsAnti R A ∧ A.card = k}

/-- **Theorem 1.3.** For all `m, n ≥ 1` there is a connected region without corner contacts for which
`θ = n * (3 * m + 4)` and `α = n * (2 * m + 4) + m`. -/
def ThreeHalves : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∃ R : Finset Cell, R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧
    theta R = n * (3 * m + 4) ∧ alpha R = n * (2 * m + 4) + m

/-! ## The theorems -/

/-- **Theorem 1.1**, see `Growth`: for every `m` there is a connected region without corner contacts, a union of
`k ≤ 2^(2^m)` rectangles, for which Partition/Extend yields at least `(1 + (1 + 1/2 + ... + 1/(m+1)) / 2) * k`
rectangles. -/
theorem franzblau_growth : Growth := by
  sorry

/-- **No constant factor is possible**, see `Unbounded`: for every `c` there is a connected region without corner
contacts for which Partition/Extend yields more than `c * θ` rectangles. -/
theorem franzblau_unbounded : Unbounded := by
  sorry

/-- **Theorem 5.1**, see `BothGrowth`: for every `m` there is a connected region without corner contacts for which
Partition/Extend yields at least `2/5 * (1 + (1 + 1/2 + ... + 1/(m+1)) / 2) * θ` rectangles in both directions,
that is, on the region and on the region with rows and columns exchanged. -/
theorem franzblau_both_growth : BothGrowth := by
  sorry

/-- **No constant factor is possible, even if the better one of the two covers is taken**, see `BothUnbounded`: for
every `c` there is a connected region without corner contacts for which Partition/Extend yields more than
`c * θ` rectangles in both directions. -/
theorem franzblau_both_unbounded : BothUnbounded := by
  sorry

/-- **Lemma 6.2**, see `OrderIrrelevant`: for every region, for both rules and for every order of the deletions, the
remaining rectangles are exactly those that contain a private cell. They cover the region, and they are contained in
every set of extended runs that covers it. -/
theorem deletion_order_irrelevant : OrderIrrelevant := by
  sorry

/-- **Theorem 6.3**, see `Deletion`: for every `c` there is a connected region without corner contacts for which more
than `c * θ` rectangles remain after the deletions, for both rules, for every order of the deletions, and in both
directions. -/
theorem deletion_unbounded : Deletion := by
  sorry

/-- **Theorem 1.3**, see `ThreeHalves`: for all `m, n ≥ 1` there is a connected region without corner contacts for which
`θ = n * (3 * m + 4)` and `α = n * (2 * m + 4) + m`. -/
theorem three_halves : ThreeHalves := by
  sorry

/-- **`θ/α` can be arbitrarily close to `3/2`:** for every `ε > 0` there is a connected region without corner contacts with
`3/2 - ε < θ/α < 3/2`. (`θ` and `α` are divided as rational numbers, and `α` is not 0.) -/
theorem close_to_three_halves : ∀ ε : ℚ, 0 < ε → ∃ R : Finset Cell, R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧
    0 < alpha R ∧ 3 / 2 - ε < (theta R : ℚ) / (alpha R : ℚ) ∧ (theta R : ℚ) / (alpha R : ℚ) < 3 / 2 := by
  sorry

end RectangleCovers
