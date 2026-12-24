module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Relation

/-! # Franzblau's heuristic has no constant factor: the statement

Everything that has to be compared with the paper "Covering orthogonal polygons with rectangles":
the words of Section 1.1 (region, rectangle, `θ`, connected, corner contact), the heuristic
Partition/Extend of Section 1.2, and Theorem 1.1 (`Growth`, `Unbounded`).
The proofs are in `RectangleCovers.Main`. -/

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

end RectangleCovers
