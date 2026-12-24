module

public import RectangleCovers.DelMain

/-! # The axioms behind `deletion` and `orderIrrelevant`

This file compiles only if the lists below are exactly right: both theorems rest on the three standard axioms of
Lean and on nothing else, in particular not on `sorry`. -/

@[expose] public section

namespace RectangleCovers

example : Deletion := deletion
example : OrderIrrelevant := orderIrrelevant

/-- info: 'RectangleCovers.deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deletion

/-- info: 'RectangleCovers.orderIrrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms orderIrrelevant

end RectangleCovers
