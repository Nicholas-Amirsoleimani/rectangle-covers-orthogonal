module

public import RectangleCovers.DelStatement
public import RectangleCovers.Faithful

/-! # Private cells, and Lemma 6.2 (Section 6.1)

`Priv R x y a b` says in terms of runs that `(x, y)` is a private cell and `[a, b)` is its run. Its last condition
is Lemma 6.1(b), written with inequalities: the run of every row that the cell sees contains `[a, b)`. All later
files use `Priv`. Here it is compared with `Private` in one direction, which is the one that Theorem 6.3 needs.
(The other direction follows from `private_iff` in `RectangleCovers.DelFaithful`.) Then Lemma 6.2 is proved. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- All cells of row `y` in the columns `a, ..., b - 1` belong to `R`. -/
def Full (R : Finset Cell) (y a b : ℤ) : Prop := ∀ x, a ≤ x → x < b → (x, y) ∈ R

/-- `(x, y)` is a private cell of `R`, and `[a, b)` is its run. -/
structure Priv (R : Finset Cell) (x y a b : ℤ) : Prop where
  run : RowRun R y a b
  left : a ≤ x
  right : x < b
  /-- Let `[a', b')` be the run of `(x, y')`. If `(x, y)` sees the row `y'`, that is, if all rows from `y` to `y'`
  are full in the columns of this run, then `[a', b')` contains `[a, b)`. -/
  alone : ∀ y' a' b', RowRun R y' a' b' → a' ≤ x → x < b' → (∀ w ∈ Finset.uIcc y y', Full R w a' b') → a' ≤ a ∧ b ≤ b'

variable {R : Finset Cell}

/-- If a row is full in the columns `[a', b')`, then these columns lie in the run of each of them. -/
theorem RowRun.of_full {x y a b a' b' : ℤ} (h : RowRun R y a b) (h1 : a ≤ x) (h2 : x < b) (h' : Full R y a' b')
    (h3 : a' ≤ x) (h4 : x < b') : a ≤ a' ∧ b' ≤ b := by
  constructor
  · by_contra h5
    exact h.left (h' (a - 1) (by omega) (by omega))
  · by_contra h5
    exact h.right (h' b (by omega) (by omega))

/-- A cell lies in only one run. -/
theorem RowRun.unique {x y a b a' b' : ℤ} (h : RowRun R y a b) (h1 : a ≤ x) (h2 : x < b) (h' : RowRun R y a' b')
    (h3 : a' ≤ x) (h4 : x < b') : a = a' ∧ b = b' := by
  have k1 := h.of_full h1 h2 h'.mem h3 h4
  have k2 := h'.of_full h3 h4 h.mem h1 h2
  omega

/-- The extended run that arises from the run `[a, b)` in row `y`: it has the same columns, and it consists of all
rows that are reached from `y` through rows that are full in these columns. -/
theorem RowRun.mem_extend {x y a b : ℤ} (h : RowRun R y a b) (h1 : a ≤ x) (h2 : x < b) (q : Cell) :
    q ∈ extend R (piece R (x, y)) ↔ (a ≤ q.1 ∧ q.1 < b) ∧ ∀ w ∈ Finset.uIcc y q.2, Full R w a b := by
  obtain ⟨a₁, b₁, c, d, c', d', r1, r2, r3, r4, _, r5, r6, ⟨x1, hx1, hx1'⟩, x2, hx2, hx2'⟩ := heuristic (h.mem x h1 h2)
  have r1' : RowRun R y a₁ b₁ := r1
  have r2' : a₁ ≤ x ∧ x < b₁ := r2
  have r3' : c ≤ y ∧ y < d := r3
  obtain ⟨e1, e2⟩ := h.unique h1 h2 r1' r2'.1 r2'.2
  subst e1 e2
  have hq : q ∈ extend R (piece R (x, y)) ↔ (a ≤ q.1 ∧ q.1 < b) ∧ (c' ≤ q.2 ∧ q.2 < d') := by
    rw [r5]
    exact mem_box (x := q.1) (y := q.2)
  rw [hq]
  refine and_congr_right fun _ => ⟨fun h3 w hw z z1 z2 => ?_, fun h3 => ⟨?_, ?_⟩⟩
  · have hw' := Finset.mem_uIcc'.1 hw
    exact r6 (mem_box.2 ⟨⟨z1, z2⟩, by omega⟩)
  · by_contra h4
    exact hx1' (h3 (c' - 1) (Finset.mem_uIcc'.2 (by omega)) x1 hx1.1 hx1.2)
  · by_contra h4
    exact hx2' (h3 d' (Finset.mem_uIcc'.2 (by omega)) x2 hx2.1 hx2.2)

/-- Every cell of `R` gives an extended run. -/
theorem extend_mem {p : Cell} (hp : p ∈ R) : extend R (piece R p) ∈ partitionExtend R :=
  Finset.mem_image.2 ⟨p, hp, rfl⟩

/-- Every extended run arises from a run, as in `RowRun.mem_extend`. -/
theorem mem_partitionExtend {Q : Set Cell} (hQ : Q ∈ partitionExtend R) : ∃ y a b, RowRun R y a b ∧
    ∀ q : Cell, q ∈ Q ↔ (a ≤ q.1 ∧ q.1 < b) ∧ ∀ w ∈ Finset.uIcc y q.2, Full R w a b := by
  obtain ⟨⟨x, y⟩, hp, e⟩ := Finset.mem_image.1 hQ
  obtain ⟨a, b, h, h1, h2⟩ := exists_rowRun hp
  refine ⟨y, a, b, h, fun q => ?_⟩
  rw [← e]
  exact h.mem_extend h1 h2 q

/-! ## `Priv` and `Private` -/

theorem Priv.mem {x y a b : ℤ} (h : Priv R x y a b) : (x, y) ∈ R := h.run.mem x h.left h.right

/-- A cell lies in the extended run that arises from its own run. -/
theorem RowRun.mem_self {x y a b : ℤ} (h : RowRun R y a b) (h1 : a ≤ x) (h2 : x < b) :
    (x, y) ∈ extend R (piece R (x, y)) := by
  refine (h.mem_extend h1 h2 (x, y)).2 ⟨⟨h1, h2⟩, fun w hw => ?_⟩
  have hw' : w ∈ Finset.uIcc y y := hw
  have hw'' := Finset.mem_uIcc'.1 hw'
  have e : w = y := by omega
  rw [e]
  exact h.mem

/-- There is only one extended run that contains a cell with `Priv`: the one that arises from its own run. -/
theorem Priv.eq_extend {x y a b : ℤ} (h : Priv R x y a b) {Q : Set Cell} (hQ : Q ∈ partitionExtend R)
    (hx : (x, y) ∈ Q) : Q = extend R (piece R (x, y)) := by
  obtain ⟨y', a', b', h1, h2⟩ := mem_partitionExtend hQ
  obtain ⟨⟨h3, h4⟩, h5⟩ := (h2 (x, y)).1 hx
  have h3' : a' ≤ x := h3
  have h4' : x < b' := h4
  have h5' : ∀ w ∈ Finset.uIcc y' y, Full R w a' b' := h5
  have h6 : ∀ w ∈ Finset.uIcc y y', Full R w a' b' := fun w hw => h5' w (by rw [Finset.uIcc_comm]; exact hw)
  obtain ⟨h7, h8⟩ := h.alone y' a' b' h1 h3' h4' h6
  obtain ⟨h9, h10⟩ := h.run.of_full h.left h.right (h6 y Finset.left_mem_uIcc) h3' h4'
  have e1 : a' = a := by omega
  have e2 : b' = b := by omega
  subst e1 e2
  ext q
  rw [h2 q, h.run.mem_extend h.left h.right q]
  refine and_congr_right fun _ => ⟨fun k w hw => ?_, fun k w hw => ?_⟩
  · have hw' := Finset.mem_uIcc'.1 hw
    by_cases k1 : w ∈ Finset.uIcc y y'
    · exact h6 w k1
    · have k2 : ¬ (y ≤ w ∧ w ≤ y' ∨ y' ≤ w ∧ w ≤ y) := fun k3 => k1 (Finset.mem_uIcc'.2 k3)
      exact k w (Finset.mem_uIcc'.2 (by omega))
  · have hw' := Finset.mem_uIcc'.1 hw
    by_cases k1 : w ∈ Finset.uIcc y y'
    · exact h6 w k1
    · have k2 : ¬ (y ≤ w ∧ w ≤ y' ∨ y' ≤ w ∧ w ≤ y) := fun k3 => k1 (Finset.mem_uIcc'.2 k3)
      exact k w (Finset.mem_uIcc'.2 (by omega))

/-- A cell with `Priv` is private. -/
theorem Priv.private {x y a b : ℤ} (h : Priv R x y a b) : Private R (x, y) :=
  ⟨extend R (piece R (x, y)), ⟨extend_mem h.mem, h.run.mem_self h.left h.right⟩, fun _ hQ => h.eq_extend hQ.1 hQ.2⟩

theorem mem_withPrivate {Q : Set Cell} : Q ∈ withPrivate R ↔ Q ∈ partitionExtend R ∧ ∃ p ∈ Q, Private R p := by
  classical
  exact Finset.mem_filter

/-- If every pair `(a, b)` in `S` is the run `[a, b)` of a private cell, then `p*(R) ≥ |S|`: different runs give
different extended runs. -/
theorem card_le_pStar (S : Finset (ℤ × ℤ)) (h : ∀ z ∈ S, ∃ x y, Priv R x y z.1 z.2) : S.card ≤ pStar R := by
  classical
  have h' : ∀ z : ℤ × ℤ, ∃ p : Cell, z ∈ S → Priv R p.1 p.2 z.1 z.2 := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨x, y, hy⟩ := h z hz
      exact ⟨(x, y), fun _ => hy⟩
    · exact ⟨(0, 0), fun h1 => absurd h1 hz⟩
  choose p hp using h'
  refine Finset.card_le_card_of_injOn (fun z => extend R (piece R (p z))) ?_ ?_
  · intro z hz
    have h1 := hp z hz
    exact mem_withPrivate.2 ⟨extend_mem h1.mem, p z, h1.run.mem_self h1.left h1.right, h1.private⟩
  · intro z hz z' hz' e
    have r1 := hp z hz
    have r2 := hp z' hz'
    have e1 : extend R (piece R (p z)) = extend R (piece R (p z')) := e
    have k1 : ∀ x, z.1 ≤ x → x < z.2 → z'.1 ≤ x ∧ x < z'.2 := by
      intro x x1 x2
      have m1 : (x, (p z).2) ∈ extend R (piece R (p z)) := by
        refine (r1.run.mem_extend r1.left r1.right (x, (p z).2)).2 ⟨⟨x1, x2⟩, fun w hw => ?_⟩
        have hw' : w ∈ Finset.uIcc (p z).2 (p z).2 := hw
        have hw'' := Finset.mem_uIcc'.1 hw'
        have e2 : w = (p z).2 := by omega
        rw [e2]
        exact r1.run.mem
      rw [e1] at m1
      exact ((r2.run.mem_extend r2.left r2.right (x, (p z).2)).1 m1).1
    have k2 : ∀ x, z'.1 ≤ x → x < z'.2 → z.1 ≤ x ∧ x < z.2 := by
      intro x x1 x2
      have m1 : (x, (p z').2) ∈ extend R (piece R (p z')) := by
        refine (r2.run.mem_extend r2.left r2.right (x, (p z').2)).2 ⟨⟨x1, x2⟩, fun w hw => ?_⟩
        have hw' : w ∈ Finset.uIcc (p z').2 (p z').2 := hw
        have hw'' := Finset.mem_uIcc'.1 hw'
        have e2 : w = (p z').2 := by omega
        rw [e2]
        exact r2.run.mem
      rw [← e1] at m1
      exact ((r1.run.mem_extend r1.left r1.right (x, (p z').2)).1 m1).1
    have l1 := r1.run.lt
    have l2 := r2.run.lt
    have k3 := k1 z.1 le_rfl l1
    have k4 := k1 (z.2 - 1) (by omega) (by omega)
    have k5 := k2 z'.1 le_rfl l2
    have k6 := k2 (z'.2 - 1) (by omega) (by omega)
    exact Prod.ext (by omega) (by omega)

/-! ## Lemma 6.1(d) -/

/-- **Lemma 6.1(d).** Every cell of `R` sees a row in which the cell of its column is private. -/
theorem exists_priv {x y : ℤ} (h : (x, y) ∈ R) :
    ∃ y' a b, Priv R x y' a b ∧ ∀ w ∈ Finset.uIcc y y', Full R w a b := by
  have key : ∀ (n : ℕ) (y' a b : ℤ), b - a ≤ n → RowRun R y' a b → a ≤ x → x < b →
      (∀ w ∈ Finset.uIcc y y', Full R w a b) → ∃ y' a b, Priv R x y' a b ∧ ∀ w ∈ Finset.uIcc y y', Full R w a b := by
    intro n
    induction n with
    | zero =>
      intro y' a b h1 h2 h3 h4 _
      omega
    | succ n ih =>
      intro y' a b h1 h2 h3 h4 h5
      by_cases h6 : ∀ y'' a' b', RowRun R y'' a' b' → a' ≤ x → x < b' →
          (∀ w ∈ Finset.uIcc y' y'', Full R w a' b') → a' ≤ a ∧ b ≤ b'
      · exact ⟨y', a, b, ⟨h2, h3, h4, h6⟩, h5⟩
      · push Not at h6
        obtain ⟨y'', a', b', k1, k2, k3, k4, k5⟩ := h6
        have k6 := h2.of_full h3 h4 (k4 y' Finset.left_mem_uIcc) k2 k3
        have k7 : ¬ (a' ≤ a ∧ b ≤ b') := fun k8 => absurd k8.2 (not_le_of_gt (k5 k8.1))
        refine ih y'' a' b' (by omega) k1 k2 k3 fun w hw => ?_
        have hw' := Finset.mem_uIcc'.1 hw
        by_cases k9 : w ∈ Finset.uIcc y y'
        · intro z z1 z2
          exact h5 w k9 z (by omega) (by omega)
        · have k10 : ¬ (y ≤ w ∧ w ≤ y' ∨ y' ≤ w ∧ w ≤ y) := fun k3 => k9 (Finset.mem_uIcc'.2 k3)
          exact k4 w (Finset.mem_uIcc'.2 (by omega))
  obtain ⟨a, b, h1, h2, h3⟩ := exists_rowRun h
  refine key (b - a).toNat y a b (by omega) h1 h2 h3 fun w hw => ?_
  have hw' := Finset.mem_uIcc'.1 hw
  have e : w = y := by omega
  rw [e]
  exact h1.mem

/-! ## The two rules (Lemma 6.2) -/

/-- What rule (ii) deletes can be deleted by rule (i) as well. -/
theorem DeleteNarrower.covered {F F' : Finset (Set Cell)} (h : DeleteNarrower F F') : DeleteCovered F F' := by
  obtain ⟨Q, hQ, h1, h2⟩ := h
  refine ⟨Q, hQ, fun p hp => ?_, h2⟩
  obtain ⟨Q', h3, h4, h5⟩ := h1 p hp
  exact ⟨Q', h3, fun e => by rw [e] at h4; exact lt_irrefl _ h4, h5⟩

/-- A rectangle with a private cell is not deleted. -/
theorem DeleteCovered.keeps {F F' : Finset (Set Cell)} (h : DeleteCovered F F') (h1 : F ⊆ partitionExtend R)
    (h2 : withPrivate R ⊆ F) : F' ⊆ partitionExtend R ∧ withPrivate R ⊆ F' := by
  classical
  obtain ⟨Q, hQ, h3, e⟩ := h
  have e' : ∀ S, S ∈ F' ↔ S ≠ Q ∧ S ∈ F := by
    intro S
    rw [e]
    exact Finset.mem_erase
  refine ⟨fun S hS => h1 ((e' S).1 hS).2, fun S hS => (e' S).2 ⟨fun e2 => ?_, h2 hS⟩⟩
  obtain ⟨hS1, p, hp, hu⟩ := mem_withPrivate.1 hS
  subst e2
  obtain ⟨Q', k1, k2, k3⟩ := h3 p hp
  exact k2 (hu.unique ⟨h1 k1, k3⟩ ⟨hS1, hp⟩)

/-- The same for any sequence of deletions by rule (i). -/
theorem keeps {F : Finset (Set Cell)} (h : Relation.ReflTransGen DeleteCovered (partitionExtend R) F) :
    F ⊆ partitionExtend R ∧ withPrivate R ⊆ F := by
  induction h with
  | refl => exact ⟨fun _ h => h, fun _ h => (mem_withPrivate.1 h).1⟩
  | tail _ h2 ih => exact h2.keeps ih.1 ih.2

/-- The same for both rules. -/
theorem LeftOver.keeps {F : Finset (Set Cell)} (h : LeftOver R F) : F ⊆ partitionExtend R ∧ withPrivate R ⊆ F := by
  rcases h with h | h
  · exact RectangleCovers.keeps h.1
  · exact RectangleCovers.keeps (path_mono (fun _ _ h1 => h1.covered) h.1)

/-- At least `p*(R)` rectangles remain. This half of Lemma 6.2 is all that Theorem 6.3 needs. -/
theorem LeftOver.pStar_le {F : Finset (Set Cell)} (h : LeftOver R F) : pStar R ≤ F.card :=
  Finset.card_le_card h.keeps.2

/-- An interval of columns that is properly contained in another one is narrower. -/
theorem width_lt {Q Q' : Set Cell} {a b a' b' : ℤ} (h : ∀ x, (∃ q ∈ Q, q.1 = x) ↔ a ≤ x ∧ x < b)
    (h' : ∀ x, (∃ q ∈ Q', q.1 = x) ↔ a' ≤ x ∧ x < b') (h1 : a ≤ a') (h2 : b' ≤ b) (h3 : a < a' ∨ b' < b) (h4 : a < b) :
    width Q' < width Q := by
  have e : Prod.fst '' Q = Set.Ico a b := by
    ext x
    exact h x
  have e' : Prod.fst '' Q' = Set.Ico a' b' := by
    ext x
    exact h' x
  show (Prod.fst '' Q').ncard < (Prod.fst '' Q).ncard
  rw [e, e']
  refine Set.ncard_lt_ncard ⟨fun x hx => ⟨h1.trans hx.1, hx.2.trans_le h2⟩, fun h5 => ?_⟩ (Set.finite_Ico a b)
  have h6 : a' ≤ a ∧ a < b' := h5 (show a ≤ a ∧ a < b by omega)
  have h7 : a' ≤ b - 1 ∧ b - 1 < b' := h5 (show a ≤ b - 1 ∧ b - 1 < b by omega)
  omega

/-- The columns of the extended run that arises from the run `[a, b)` are those from `a` to `b - 1`. -/
theorem cols_of_mem {Q : Set Cell} {y a b : ℤ} (h : RowRun R y a b)
    (h' : ∀ q : Cell, q ∈ Q ↔ (a ≤ q.1 ∧ q.1 < b) ∧ ∀ w ∈ Finset.uIcc y q.2, Full R w a b) (x : ℤ) :
    (∃ q ∈ Q, q.1 = x) ↔ a ≤ x ∧ x < b := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ((h' q).1 hq).1
  · intro hx
    refine ⟨(x, y), (h' (x, y)).2 ⟨hx, fun w hw => ?_⟩, rfl⟩
    have hw' : w ∈ Finset.uIcc y y := hw
    have hw'' := Finset.mem_uIcc'.1 hw'
    have e : w = y := by omega
    rw [e]
    exact h.mem

/-- Every cell of an extended run without private cells also lies in a narrower extended run that contains a
private cell. -/
theorem narrower_cover {Q : Set Cell} (hQ : Q ∈ partitionExtend R) (h : Q ∉ withPrivate R) {p : Cell} (hp : p ∈ Q) :
    ∃ Q' ∈ withPrivate R, width Q' < width Q ∧ p ∈ Q' := by
  obtain ⟨y, a, b, h1, h2⟩ := mem_partitionExtend hQ
  obtain ⟨⟨h3, h4⟩, h5⟩ := (h2 p).1 hp
  obtain ⟨y', a', b', h6, h7⟩ := exists_priv (h1.mem p.1 h3 h4)
  have h8 := h1.of_full h3 h4 (h7 y Finset.left_mem_uIcc) h6.left h6.right
  have m1 := h6.run.mem_extend h6.left h6.right
  have k1 : extend R (piece R (p.1, y')) ∈ withPrivate R :=
    mem_withPrivate.2 ⟨extend_mem h6.mem, (p.1, y'), h6.run.mem_self h6.left h6.right, h6.private⟩
  refine ⟨_, k1, ?_, ?_⟩
  · refine width_lt (cols_of_mem h1 h2) (cols_of_mem h6.run m1) h8.1 h8.2 ?_ h1.lt
    by_contra h9
    have e1 : a' = a := by omega
    have e2 : b' = b := by omega
    subst e1 e2
    have m2 : (p.1, y') ∈ Q := by
      refine (h2 (p.1, y')).2 ⟨⟨h3, h4⟩, h7⟩
    exact h (mem_withPrivate.2 ⟨hQ, (p.1, y'), m2, h6.private⟩)
  · refine (m1 p).2 ⟨⟨h6.left, h6.right⟩, fun w hw => ?_⟩
    have hw' := Finset.mem_uIcc'.1 hw
    by_cases k3 : w ∈ Finset.uIcc y y'
    · exact h7 w k3
    · have k2 : ¬ (y ≤ w ∧ w ≤ y' ∨ y' ≤ w ∧ w ≤ y) := fun k4 => k3 (Finset.mem_uIcc'.2 k4)
      intro z z1 z2
      exact h5 w (Finset.mem_uIcc'.2 (by omega)) z (by omega) (by omega)

/-- As long as all extended runs with a private cell are present, every other one can be deleted by rule (ii). -/
theorem can_delete {F : Finset (Set Cell)} (h1 : F ⊆ partitionExtend R) (h2 : withPrivate R ⊆ F) {Q : Set Cell} (hQ : Q ∈ F)
    (h : Q ∉ withPrivate R) : ∀ p ∈ Q, ∃ Q' ∈ F, width Q' < width Q ∧ p ∈ Q' := by
  intro p hp
  obtain ⟨Q', h3, h4⟩ := narrower_cover (h1 hQ) h hp
  exact ⟨Q', h2 h3, h4⟩

/-- If rule (ii) allows no further deletion, then exactly the extended runs with a private cell are left. -/
theorem eq_withPrivate {F : Finset (Set Cell)} (h1 : F ⊆ partitionExtend R) (h2 : withPrivate R ⊆ F)
    (h3 : ∀ F', ¬ DeleteNarrower F F') : F = withPrivate R := by
  refine Finset.Subset.antisymm (fun Q hQ => ?_) h2
  by_contra h
  exact h3 _ ⟨Q, hQ, can_delete h1 h2 hQ h, rfl⟩

/-- Rule (ii) allows to go on until only the extended runs with a private cell are left. The number `n` is only
for the induction. -/
theorem reaches_withPrivate (n : ℕ) : ∀ F : Finset (Set Cell), F ⊆ partitionExtend R → withPrivate R ⊆ F → F.card ≤ n →
    Relation.ReflTransGen DeleteNarrower F (withPrivate R) := by
  classical
  induction n with
  | zero =>
    intro F _ h2 h3
    have h4 : F = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 h3)
    have h5 : withPrivate R = F := by
      rw [h4] at h2 ⊢
      exact Finset.subset_empty.1 h2
    rw [h5]
  | succ n ih =>
    intro F h1 h2 h3
    by_cases h4 : F = withPrivate R
    · rw [← h4]
    · obtain ⟨Q, hQ, hQ'⟩ : ∃ Q ∈ F, Q ∉ withPrivate R := by
        by_contra h5
        push Not at h5
        exact h4 (Finset.Subset.antisymm h5 h2)
      have h6 : DeleteNarrower F (F.erase Q) := ⟨Q, hQ, can_delete h1 h2 hQ hQ', by congr⟩
      have h7 := h6.covered.keeps h1 h2
      have h8 : (F.erase Q).card = F.card - 1 := Finset.card_erase_of_mem hQ
      exact Relation.ReflTransGen.head h6 (ih _ h7.1 h7.2 (by omega))

/-- From this set nothing can be deleted. -/
theorem withPrivate_ends {F : Finset (Set Cell)} : ¬ DeleteCovered (withPrivate R) F := by
  classical
  intro h
  have h1 := h.keeps (R := R) (fun _ h => (mem_withPrivate.1 h).1) (fun _ h => h)
  obtain ⟨Q, hQ, _, e⟩ := h
  have h2 : Q ∈ F := h1.2 hQ
  rw [e] at h2
  exact (Finset.mem_erase.1 h2).1 rfl

/-- An extended run is contained in `R`. -/
theorem extended_subset {Q : Set Cell} (hQ : Q ∈ partitionExtend R) {p : Cell} (hp : p ∈ Q) : p ∈ R := by
  obtain ⟨y, a, b, _, h2⟩ := mem_partitionExtend hQ
  obtain ⟨⟨h3, h4⟩, h5⟩ := (h2 p).1 hp
  exact h5 p.2 Finset.right_mem_uIcc p.1 h3 h4

/-- The extended runs with a private cell cover `R`. -/
theorem withPrivate_covers {p : Cell} (hp : p ∈ R) : ∃ Q ∈ withPrivate R, p ∈ Q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨a, b, h, h1, h2⟩ := exists_rowRun hp
  have m : (x, y) ∈ extend R (piece R (x, y)) := h.mem_self h1 h2
  by_cases hQ : extend R (piece R (x, y)) ∈ withPrivate R
  · exact ⟨_, hQ, m⟩
  · obtain ⟨Q', h3, _, h4⟩ := narrower_cover (extend_mem hp) hQ m
    exact ⟨Q', h3, h4⟩

/-- They are contained in every set of extended runs that covers `R`. -/
theorem withPrivate_subset {F : Finset (Set Cell)} (h1 : F ⊆ partitionExtend R) (h2 : ∀ p ∈ R, ∃ Q ∈ F, p ∈ Q) :
    withPrivate R ⊆ F := by
  intro Q hQ
  obtain ⟨hQ1, p, hp, hu⟩ := mem_withPrivate.1 hQ
  obtain ⟨Q', h3, h4⟩ := h2 p (extended_subset hQ1 hp)
  have e : Q' = Q := hu.unique ⟨h1 h3, h4⟩ ⟨hQ1, hp⟩
  rw [← e]
  exact h3

/-- **Lemma 6.2.** -/
theorem orderIrrelevant : OrderIrrelevant := by
  intro R
  refine ⟨fun F => ?_, fun p hp => withPrivate_covers hp, fun F h1 h2 => withPrivate_subset h1 h2⟩
  have h0 : Relation.ReflTransGen DeleteNarrower (partitionExtend R) (withPrivate R) :=
    reaches_withPrivate _ _ (fun _ h => h) (fun _ h => (mem_withPrivate.1 h).1) le_rfl
  constructor
  · constructor
    · intro h
      obtain ⟨h1, h2⟩ := keeps h.1
      exact eq_withPrivate h1 h2 fun F' h3 => h.2 F' h3.covered
    · rintro rfl
      exact ⟨path_mono (fun _ _ h1 => h1.covered) h0, fun _ => withPrivate_ends⟩
  · constructor
    · intro h
      obtain ⟨h1, h2⟩ := keeps (path_mono (fun _ _ h1 => h1.covered) h.1)
      exact eq_withPrivate h1 h2 h.2
    · rintro rfl
      exact ⟨h0, fun _ h1 => withPrivate_ends h1.covered⟩

end RectangleCovers
