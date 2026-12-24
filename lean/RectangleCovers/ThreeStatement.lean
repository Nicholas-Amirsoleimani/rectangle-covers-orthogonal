module

public import RectangleCovers.Statement

/-! # Regions with `θ/α` close to `3/2`: the statement

The words that Theorem 1.3 of the paper needs besides those in `RectangleCovers.Statement`: an antirectangle and
the number `α` of Section 1.1. Then the theorem itself (`ThreeHalves`). The proofs are in `RectangleCovers.ThreeMain`. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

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

/-- For every `ε > 0` there is a connected region without corner contacts with `θ/α > 3/2 - ε`. This is only one half
of the remark that `θ/α` can be arbitrarily close to `3/2`: a region with a ratio far above `3/2` would do, too.
The whole remark is `closeToThreeHalves` in `RectangleCovers.ThreeFaithful`. -/
def NearThreeHalves : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ R : Finset Cell, R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧
    0 < alpha R ∧ 3 / 2 - ε < (theta R : ℚ) / (alpha R : ℚ)

end RectangleCovers
