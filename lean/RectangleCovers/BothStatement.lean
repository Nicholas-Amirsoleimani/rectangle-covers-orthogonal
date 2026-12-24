module

public import RectangleCovers.Statement

/-! # Franzblau's heuristic in both directions: the statement

Theorem 5.1 of the paper (`BothGrowth`) and its consequence for constant factors (`BothUnbounded`). All other
words are defined in `RectangleCovers.Statement`. The proofs are in `RectangleCovers.Both`. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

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

end RectangleCovers
