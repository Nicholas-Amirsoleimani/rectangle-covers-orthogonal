module

public import RectangleCovers.Main

/-! # The axioms behind `growth` and `unbounded`

This file compiles only if the lists below are exactly right: both theorems rest on the three standard axioms
of Lean and on nothing else, in particular not on `sorry`. -/

@[expose] public section

namespace RectangleCovers

example : Growth := growth
example : Unbounded := unbounded

/-- info: 'RectangleCovers.growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms growth

/-- info: 'RectangleCovers.unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unbounded

end RectangleCovers
