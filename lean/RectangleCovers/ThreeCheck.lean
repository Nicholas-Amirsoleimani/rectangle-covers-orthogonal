module

public import RectangleCovers.ThreeMain

/-! # The axioms behind `threeHalves` and `nearThreeHalves`

This file compiles only if the lists below are exactly right: both theorems rest on the three standard axioms
of Lean and on nothing else, in particular not on `sorry`. -/

@[expose] public section

namespace RectangleCovers

example : ThreeHalves := threeHalves
example : NearThreeHalves := nearThreeHalves

/-- `α(R)` is a true maximum, and `θ(R)` is a true minimum. -/
example (R : Finset Cell) : (∃ A, IsAnti R A ∧ A.card = alpha R) ∧ ∀ A, IsAnti R A → A.card ≤ alpha R :=
  ⟨exists_anti R, fun _ h => le_alpha h⟩
example (R : Finset Cell) : UnionOf (theta R) R ∧ ∀ k, UnionOf k R → theta R ≤ k :=
  ⟨unionOf_theta R, fun _ h => theta_le h⟩

/-- info: 'RectangleCovers.threeHalves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms threeHalves

/-- info: 'RectangleCovers.nearThreeHalves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nearThreeHalves

end RectangleCovers
