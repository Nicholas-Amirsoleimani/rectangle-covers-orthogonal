module

public import RectangleCovers.Main
public import RectangleCovers.Both
public import RectangleCovers.DelCells
public import RectangleCovers.DelMain
public import RectangleCovers.ThreeMain
public import RectangleCovers.ThreeFaithful

/-! # The proved statements

`Challenge.lean` states the eight theorems with nothing but Mathlib and the definitions they need. Here the same
statements are derived from the proofs in the folder `RectangleCovers`. -/

@[expose] public section

namespace RectangleCovers

/-- **Theorem 1.1**, see `Growth`; proved in `RectangleCovers.Main`. -/
theorem franzblau_growth : Growth := growth

/-- **No constant factor is possible**, see `Unbounded`; proved in `RectangleCovers.Main`. -/
theorem franzblau_unbounded : Unbounded := unbounded

/-- **Theorem 5.1**, see `BothGrowth`; proved in `RectangleCovers.Both`. -/
theorem franzblau_both_growth : BothGrowth := bothGrowth

/-- **No constant factor is possible, even if the better one of the two covers is taken**, see `BothUnbounded`; proved
in `RectangleCovers.Both`. -/
theorem franzblau_both_unbounded : BothUnbounded := bothUnbounded

/-- **Lemma 6.2**, see `OrderIrrelevant`; proved in `RectangleCovers.DelCells`. -/
theorem deletion_order_irrelevant : OrderIrrelevant := orderIrrelevant

/-- **Theorem 6.3**, see `Deletion`; proved in `RectangleCovers.DelMain`. -/
theorem deletion_unbounded : Deletion := deletion

/-- **Theorem 1.3**, see `ThreeHalves`; proved in `RectangleCovers.ThreeMain`. -/
theorem three_halves : ThreeHalves := threeHalves

/-- **`θ/α` can be arbitrarily close to `3/2`**; proved in `RectangleCovers.ThreeFaithful`. -/
theorem close_to_three_halves : ∀ ε : ℚ, 0 < ε → ∃ R : Finset Cell, R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧
    0 < alpha R ∧ 3 / 2 - ε < (theta R : ℚ) / (alpha R : ℚ) ∧ (theta R : ℚ) / (alpha R : ℚ) < 3 / 2 := closeToThreeHalves

end RectangleCovers
