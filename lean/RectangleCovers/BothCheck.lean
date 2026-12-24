module

public import RectangleCovers.Both

/-! # The axioms behind `bothGrowth` and `bothUnbounded`

This file compiles only if the lists below are exactly right: both theorems rest on the three standard axioms
of Lean and on nothing else, in particular not on `sorry`. -/

@[expose] public section

namespace RectangleCovers

example : BothGrowth := bothGrowth
example : BothUnbounded := bothUnbounded

/-- info: 'RectangleCovers.bothGrowth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bothGrowth

/-- info: 'RectangleCovers.bothUnbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bothUnbounded

end RectangleCovers
