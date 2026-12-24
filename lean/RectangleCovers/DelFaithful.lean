module

public import RectangleCovers.DelCells

/-! # The words of `DelStatement` compared with the paper

The proof of Theorem 6.3 does not need this file. It contains what Section 6.1 says about private cells besides
Lemma 6.2.
* `private_iff`: Lemma 6.1(b). A cell is private if and only if every row that it sees has, in its column, a run
  with the same columns as its own run.
* `pStar_least`, `theta_le_pStar`, `pStar_le_pBar`: `p*` is the smallest number of extended runs that cover `R`,
  and `θ ≤ p* ≤ p̄`.
* `remains_many`: the same rectangles remain if several rectangles are deleted at once, and if both rules are used
  in turn. -/

@[expose] public section

noncomputable section

namespace RectangleCovers
variable {R : Finset Cell}

/-! ## Private cells -/

/-- The cell `(x, y)` sees the row `y'`, and `[a', b')` is the run of `(x, y')`: all rows from `y` to `y'` are
full in the columns of this run. -/
def Sees (R : Finset Cell) (x y y' a' b' : ℤ) : Prop :=
  RowRun R y' a' b' ∧ (a' ≤ x ∧ x < b') ∧ ∀ w ∈ Finset.uIcc y y', Full R w a' b'

/-- **Lemma 6.1(b).** Let `[a, b)` be the run of `(x, y)`. The cell is private if and only if `(x, y')` has the
run `[a, b)` for all rows `y'` that `(x, y)` sees. -/
theorem private_iff {x y a b : ℤ} (h : RowRun R y a b) (h1 : a ≤ x) (h2 : x < b) :
    Private R (x, y) ↔ ∀ y' a' b', Sees R x y y' a' b' → a' = a ∧ b' = b := by
  constructor
  · rintro hu y' a' b' ⟨k1, ⟨k2, k3⟩, k4⟩
    have m1 : (x, y) ∈ extend R (piece R (x, y)) := h.mem_self h1 h2
    have m2 : (x, y) ∈ extend R (piece R (x, y')) := by
      refine (k1.mem_extend k2 k3 (x, y)).2 ⟨⟨k2, k3⟩, fun w hw => ?_⟩
      have hw' : w ∈ Finset.uIcc y' y := hw
      exact k4 w (by rw [Finset.uIcc_comm]; exact hw')
    have p1 : (x, y) ∈ R := h.mem x h1 h2
    have p2 : (x, y') ∈ R := k1.mem x k2 k3
    have e : extend R (piece R (x, y)) = extend R (piece R (x, y')) :=
      hu.unique ⟨extend_mem p1, m1⟩ ⟨extend_mem p2, m2⟩
    have c1 := cols_of_mem h (h.mem_extend h1 h2)
    have c2 := cols_of_mem k1 (k1.mem_extend k2 k3)
    have key : ∀ z, (a ≤ z ∧ z < b) ↔ (a' ≤ z ∧ z < b') := by
      intro z
      rw [← c1 z, ← c2 z, e]
    have l1 := h.lt
    have l2 := k1.lt
    have q1 := key a
    have q2 := key a'
    have q3 := key (b - 1)
    have q4 := key (b' - 1)
    omega
  · intro hs
    have hp : Priv R x y a b := by
      refine ⟨h, h1, h2, fun y' a' b' k1 k2 k3 k4 => ?_⟩
      obtain ⟨e1, e2⟩ := hs y' a' b' ⟨k1, ⟨k2, k3⟩, k4⟩
      omega
    exact hp.private

/-! ## The number `p*` -/

/-- Every set of extended runs that covers `R` has at least `p*(R)` elements. (The set `withPrivate R` has exactly
this number, and it covers `R`: `withPrivate_covers`.) -/
theorem pStar_least {F : Finset (Set Cell)} (h1 : F ⊆ partitionExtend R) (h2 : ∀ p ∈ R, ∃ Q ∈ F, p ∈ Q) :
    pStar R ≤ F.card := Finset.card_le_card (withPrivate_subset h1 h2)

/-- `p*(R) ≤ p̄(R)` -/
theorem pStar_le_pBar (R : Finset Cell) : pStar R ≤ pBar R :=
  Finset.card_le_card fun _ h => (mem_withPrivate.1 h).1

/-- A set of extended runs that covers `R` is a cover by rectangles in `R`. -/
theorem unionOf_cover {F : Finset (Set Cell)} (h1 : F ⊆ partitionExtend R) (h2 : ∀ p ∈ R, ∃ Q ∈ F, p ∈ Q) :
    UnionOf F.card R := by
  classical
  have h3 : ∀ S ∈ F, ∃ Q : Finset Cell, IsRect R Q ∧ S = ↑Q := by
    intro S hS
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (h1 hS)
    obtain ⟨a, b, c, d, c', d', _, k2, k3, k4, _, k5, k6, _⟩ := heuristic hp
    exact ⟨box a b c' d', ⟨a, b, c', d', by omega, by omega, rfl, k6⟩, k5⟩
  choose! Q hQ using h3
  refine ⟨fun i => Q (F.equivFin.symm i).1, fun i => (hQ _ (F.equivFin.symm i).2).1, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨S, hS, hpS⟩ := h2 p hp
    refine ⟨F.equivFin ⟨S, hS⟩, ?_⟩
    show p ∈ Q (F.equivFin.symm (F.equivFin ⟨S, hS⟩)).1
    rw [Equiv.symm_apply_apply]
    have h8 := (hQ S hS).2
    have h9 : p ∈ (↑(Q S) : Set Cell) := by
      rw [← h8]
      exact hpS
    exact h9
  · rintro ⟨i, hi⟩
    obtain ⟨_, _, _, _, _, _, _, h4⟩ := (hQ _ (F.equivFin.symm i).2).1
    exact h4 hi

/-- `θ(R) ≤ p*(R)` -/
theorem theta_le_pStar (R : Finset Cell) : theta R ≤ pStar R :=
  theta_le (unionOf_cover (fun _ h => (mem_withPrivate.1 h).1) fun _ hp => withPrivate_covers hp)

/-! ## Several rectangles at once, and both rules in turn -/

open Classical in
/-- Any number of rectangles are deleted at once, each of which is contained in the union of the others that are
present before this step. This allows everything that rule (i) or rule (ii) allows. -/
def DeleteMany (F F' : Finset (Set Cell)) : Prop :=
  ∃ D ⊆ F, (∀ Q ∈ D, ∀ p ∈ Q, ∃ Q' ∈ F, Q' ≠ Q ∧ p ∈ Q') ∧ F' = F \ D

/-- Rule (i) is the case of one rectangle. -/
theorem DeleteCovered.many {F F' : Finset (Set Cell)} (h : DeleteCovered F F') : DeleteMany F F' := by
  classical
  obtain ⟨Q, hQ, h1, h2⟩ := h
  refine ⟨{Q}, Finset.singleton_subset_iff.2 hQ, fun Q' hQ' => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 hQ']
    exact h1
  · rw [h2]
    ext S
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    refine Iff.trans (b := S ≠ Q ∧ S ∈ F) ?_ and_comm
    exact Finset.mem_erase

/-- A rectangle with a private cell is not deleted. -/
theorem DeleteMany.keeps {F F' : Finset (Set Cell)} (h : DeleteMany F F') (h1 : F ⊆ partitionExtend R)
    (h2 : withPrivate R ⊆ F) : F' ⊆ partitionExtend R ∧ withPrivate R ⊆ F' := by
  classical
  obtain ⟨D, hD, h3, e⟩ := h
  have e' : ∀ S, S ∈ F' ↔ S ∈ F ∧ S ∉ D := by
    intro S
    rw [e]
    exact Finset.mem_sdiff
  refine ⟨fun S hS => h1 ((e' S).1 hS).1, fun S hS => (e' S).2 ⟨h2 hS, fun hSD => ?_⟩⟩
  obtain ⟨hS1, p, hp, hu⟩ := mem_withPrivate.1 hS
  obtain ⟨Q', k1, k2, k3⟩ := h3 S hSD p hp
  exact k2 (hu.unique ⟨h1 k1, k3⟩ ⟨hS1, hp⟩)

/-- However the deletions are done, one at a time or several at once, by rule (i) or by rule (ii) or by both in
turn: when rule (ii) allows no further deletion, exactly the extended runs with a private cell are left. -/
theorem remains_many {F : Finset (Set Cell)} (h : Relation.ReflTransGen DeleteMany (partitionExtend R) F)
    (h' : ∀ F', ¬ DeleteNarrower F F') : F = withPrivate R := by
  have h1 : F ⊆ partitionExtend R ∧ withPrivate R ⊆ F := by
    clear h'
    induction h with
    | refl => exact ⟨fun _ h => h, fun _ h => (mem_withPrivate.1 h).1⟩
    | tail _ h2 ih => exact h2.keeps ih.1 ih.2
  exact eq_withPrivate h1.1 h1.2 h'

/-- info: 'RectangleCovers.private_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms private_iff

/-- info: 'RectangleCovers.theta_le_pStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theta_le_pStar

/-- info: 'RectangleCovers.remains_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms remains_many

end RectangleCovers
