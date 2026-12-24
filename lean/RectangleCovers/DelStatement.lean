module

public import RectangleCovers.BothStatement
public import Mathlib.Data.Set.Card

/-! # Deleting covered rectangles: the statement

Lemma 6.2 (`OrderIrrelevant`) and Theorem 6.3 (`Deletion`) of the paper, and the words that they need besides
those in `RectangleCovers.Statement` and `transpose` in `RectangleCovers.BothStatement`: private cells, the number
`p*`, and the two rules for deleting rectangles. The lemma is proved in `RectangleCovers.DelCells` and the theorem
in `RectangleCovers.DelMain`. `RectangleCovers.DelFaithful` compares the words with Lemma 6.1 and with the remarks
after Lemma 6.2. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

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

end RectangleCovers
