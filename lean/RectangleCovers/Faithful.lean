module

public import RectangleCovers.Cells
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith

/-! # The definitions in `Statement` compared with the words of the paper

The other files do not need this one. It is for readers who do not want to take the definition of
Partition/Extend on trust:
* `cut_iff_onChord`: a side is `Cut` if and only if it lies on a horizontal chord from a reflex corner;
* `heuristic`: the `piece` of a cell is a rectangle with the columns of the run through this cell, and `extend`
  turns it into the rectangle with the same columns that is as high as possible (Lemma 2.1);
* `unionOf_pBar`, `theta_le_pBar`: the rectangles that Partition/Extend yields cover the region, so `θ ≤ p̄`. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-! ## Cuts are chords from reflex corners -/

/-- The point between the columns `i - 1` and `i` and between the rows `j` and `j + 1` is a reflex corner of `R`:
exactly three of the four cells around it belong to `R`. -/
def Reflex (R : Finset Cell) (i j : ℤ) : Prop :=
  ((i - 1, j) ∉ R ∧ (i, j) ∈ R ∧ (i - 1, j + 1) ∈ R ∧ (i, j + 1) ∈ R) ∨
  ((i - 1, j) ∈ R ∧ (i, j) ∉ R ∧ (i - 1, j + 1) ∈ R ∧ (i, j + 1) ∈ R) ∨
  ((i - 1, j) ∈ R ∧ (i, j) ∈ R ∧ (i - 1, j + 1) ∉ R ∧ (i, j + 1) ∈ R) ∨
  ((i - 1, j) ∈ R ∧ (i, j) ∈ R ∧ (i - 1, j + 1) ∈ R ∧ (i, j + 1) ∉ R)

/-- The common side of `(x, y)` and `(x, y + 1)` lies on a horizontal segment, from the left side of column `i` to
the left side of column `k`, that runs inside `R` and has a reflex corner at one end. (A chord of the paper
goes on from the reflex corner to the boundary; it is the longest of these segments.) -/
def OnChord (R : Finset Cell) (x y : ℤ) : Prop :=
  ∃ i k, i ≤ x ∧ x < k ∧ (∀ z, i ≤ z → z < k → (z, y) ∈ R ∧ (z, y + 1) ∈ R) ∧ (Reflex R i y ∨ Reflex R k y)

/-- A side is `Cut` if and only if it lies on a horizontal chord from a reflex corner. -/
theorem cut_iff_onChord {R : Finset Cell} {x y : ℤ} : Cut R x y ↔ OnChord R x y := by
  constructor
  · rintro ⟨u, hu, h⟩
    have huu := hu u Finset.right_mem_uIcc
    rcases h with h | h
    · have h1 : u ≤ x := by
        by_contra h2
        have h3 := hu (u - 1) (Finset.mem_uIcc'.2 (by omega))
        exact h ⟨fun _ => h3.2, fun _ => h3.1⟩
      refine ⟨u, x + 1, h1, by omega, fun z z1 z2 => hu z (Finset.mem_uIcc'.2 (by omega)), Or.inl ?_⟩
      by_cases h4 : (u - 1, y) ∈ R
      · have h5 : (u - 1, y + 1) ∉ R := fun h6 => h ⟨fun _ => h6, fun _ => h4⟩
        exact Or.inr (Or.inr (Or.inl ⟨h4, huu.1, h5, huu.2⟩))
      · have h5 : (u - 1, y + 1) ∈ R := by
          by_contra h6
          exact h ⟨fun h7 => absurd h7 h4, fun h7 => absurd h7 h6⟩
        exact Or.inl ⟨h4, huu.1, h5, huu.2⟩
    · have h1 : x ≤ u := by
        by_contra h2
        have h3 := hu (u + 1) (Finset.mem_uIcc'.2 (by omega))
        exact h ⟨fun _ => h3.2, fun _ => h3.1⟩
      refine ⟨x, u + 1, le_rfl, by omega, fun z z1 z2 => hu z (Finset.mem_uIcc'.2 (by omega)), Or.inr ?_⟩
      have e : u + 1 - 1 = u := by omega
      unfold Reflex
      rw [e]
      by_cases h4 : (u + 1, y) ∈ R
      · have h5 : (u + 1, y + 1) ∉ R := fun h6 => h ⟨fun _ => h6, fun _ => h4⟩
        exact Or.inr (Or.inr (Or.inr ⟨huu.1, h4, huu.2, h5⟩))
      · have h5 : (u + 1, y + 1) ∈ R := by
          by_contra h6
          exact h ⟨fun h7 => absurd h7 h4, fun h7 => absurd h7 h6⟩
        exact Or.inr (Or.inl ⟨huu.1, h4, huu.2, h5⟩)
  · rintro ⟨i, k, h1, h2, h3, h | h⟩
    · refine ⟨i, fun z hz => ?_, Or.inl ?_⟩
      · have hz' := Finset.mem_uIcc'.1 hz
        exact h3 z (by omega) (by omega)
      · intro h4
        have h5 := h3 i le_rfl (by omega)
        rcases h with h | h | h | h
        · exact h.1 (h4.2 h.2.2.1)
        · exact h.2.1 h5.1
        · exact h.2.2.1 (h4.1 h.1)
        · exact h.2.2.2 h5.2
    · refine ⟨k - 1, fun z hz => ?_, Or.inr ?_⟩
      · have hz' := Finset.mem_uIcc'.1 hz
        exact h3 z (by omega) (by omega)
      · intro h4
        have e : k - 1 + 1 = k := by omega
        rw [e] at h4
        have h5 := h3 (k - 1) (by omega) (by omega)
        rcases h with h | h | h | h
        · exact h.1 h5.1
        · exact h.2.1 (h4.2 h.2.2.2)
        · exact h.2.2.1 h5.2
        · exact h.2.2.2 (h4.1 h.2.1)

/-! ## Largest intervals -/

/-- Let `f` be a property of integers that holds at `z₀` and nowhere outside of a bounded range. Then it holds on a
largest interval `[a, b)` around `z₀`. -/
theorem exists_stretch {f : ℤ → Prop} {z₀ B : ℤ} (h0 : f z₀) (hB : ∀ z, f z → -B < z ∧ z < B) :
    ∃ a b, a ≤ z₀ ∧ z₀ < b ∧ ¬ f (a - 1) ∧ ¬ f b ∧ ∀ z, (∀ w ∈ Finset.uIcc z₀ z, f w) ↔ a ≤ z ∧ z < b := by
  have h00 := hB z₀ h0
  have hu : ¬ f B := fun h => by have h1 := hB B h; omega
  have hl : ¬ f (-B) := fun h => by have h1 := hB (-B) h; omega
  obtain ⟨b, hb, b3⟩ := Int.exists_least_of_bdd (P := fun z => z₀ ≤ z ∧ ¬ f z) ⟨z₀, fun z hz => hz.1⟩
    ⟨B, (show z₀ ≤ B ∧ ¬ f B from ⟨by omega, hu⟩)⟩
  obtain ⟨a, ha, a3⟩ := Int.exists_greatest_of_bdd (P := fun z => z ≤ z₀ ∧ ¬ f z) ⟨z₀, fun z hz => hz.1⟩
    ⟨-B, (show -B ≤ z₀ ∧ ¬ f (-B) from ⟨by omega, hl⟩)⟩
  have b1 : z₀ ≤ b := hb.1
  have b2 : ¬ f b := hb.2
  have a1 : a ≤ z₀ := ha.1
  have a2 : ¬ f a := ha.2
  have b4 : b ≠ z₀ := fun e => b2 (by rw [e]; exact h0)
  have a4 : a ≠ z₀ := fun e => a2 (by rw [e]; exact h0)
  refine ⟨a + 1, b, by omega, by omega, ?_, b2, fun z => ⟨fun h => ⟨?_, ?_⟩, fun h w hw => ?_⟩⟩
  · rw [add_sub_cancel_right]
    exact a2
  · by_contra h1
    exact a2 (h a (Finset.mem_uIcc'.2 (by omega)))
  · by_contra h1
    exact b2 (h b (Finset.mem_uIcc'.2 (by omega)))
  · have hw' := Finset.mem_uIcc'.1 hw
    by_contra h1
    rcases le_total z₀ w with h2 | h2
    · have h3 : b ≤ w := b3 w ⟨h2, h1⟩
      omega
    · have h3 : w ≤ a := a3 w ⟨h2, h1⟩
      omega

/-- The coordinates of the cells of a region are bounded. -/
theorem exists_bound (R : Finset Cell) : ∃ B : ℤ, ∀ p ∈ R, (-B < p.1 ∧ p.1 < B) ∧ (-B < p.2 ∧ p.2 < B) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨0, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | insert q S _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (max (max (q.1 + 1) (1 - q.1)) (max (q.2 + 1) (1 - q.2))), fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]
      omega
    · have h1 := hB p h
      omega

/-- Every cell of `R` lies in a run. -/
theorem exists_rowRun {R : Finset Cell} {x y : ℤ} (h : (x, y) ∈ R) : ∃ a b, RowRun R y a b ∧ a ≤ x ∧ x < b := by
  obtain ⟨B, hB⟩ := exists_bound R
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := exists_stretch (f := fun z => (z, y) ∈ R) (z₀ := x) (B := B) h
    (fun z hz => (hB _ hz).1)
  exact ⟨a, b, ⟨by omega, fun z z1 z2 => (h5 z).2 ⟨z1, z2⟩ z Finset.right_mem_uIcc, h3, h4⟩, h1, h2⟩

/-! ## Pieces are rectangles (Lemma 2.1) -/

/-- If two consecutive rows have runs with the same columns, no side between these two runs is cut. -/
theorem not_cut_of_runs {R : Finset Cell} {x y a b : ℤ} (h : RowRun R y a b) (h' : RowRun R (y + 1) a b) (h1 : a ≤ x)
    (h2 : x < b) : ¬ Cut R x y := by
  rintro ⟨u, hu, h3⟩
  have u1 : a ≤ u := by
    by_contra h4
    exact h.left (hu (a - 1) (Finset.mem_uIcc'.2 (by omega))).1
  have u2 : u < b := by
    by_contra h4
    exact h.right (hu b (Finset.mem_uIcc'.2 (by omega))).1
  rcases h3 with h3 | h3
  · apply h3
    rcases eq_or_lt_of_le u1 with e | e
    · rw [← e]
      exact ⟨fun k => absurd k h.left, fun k => absurd k h'.left⟩
    · exact ⟨fun _ => h'.mem _ (by omega) (by omega), fun _ => h.mem _ (by omega) (by omega)⟩
  · apply h3
    rcases eq_or_lt_of_le (show u + 1 ≤ b by omega) with e | e
    · rw [e]
      exact ⟨fun k => absurd k h.right, fun k => absurd k h'.right⟩
    · exact ⟨fun _ => h'.mem _ (by omega) (by omega), fun _ => h.mem _ (by omega) (by omega)⟩

/-- The piece of a cell in row `y`: the columns of its run, and all rows that are reached from `y` through rows in
which the same columns are a run. -/
theorem RowRun.mem_piece {R : Finset Cell} {x y a b : ℤ} (h : RowRun R y a b) (h1 : a ≤ x) (h2 : x < b) (q : Cell) :
    q ∈ piece R (x, y) ↔ (a ≤ q.1 ∧ q.1 < b) ∧ ∀ w ∈ Finset.uIcc y q.2, RowRun R w a b := by
  constructor
  · intro hq
    have h3 : Relation.ReflTransGen (Linked R) (x, y) q := hq
    clear hq
    induction h3 with
    | refl =>
      refine ⟨⟨h1, h2⟩, fun w hw => ?_⟩
      have hw' : w ∈ Finset.uIcc y y := hw
      have hw'' := Finset.mem_uIcc'.1 hw'
      have e : w = y := by omega
      rw [e]
      exact h
    | @tail p q h4 h5 ih =>
      obtain ⟨i1, i2⟩ := ih
      have i3 := i2 p.2 Finset.right_mem_uIcc
      obtain ⟨j1, j2⟩ := i3.linked i1.1 i1.2 h5
      refine ⟨j2, fun w hw => ?_⟩
      have h6 : q.2 = p.2 ∨ q.2 = p.2 + 1 ∨ p.2 = q.2 + 1 := by
        rcases h5.2.2.1 with ⟨e, _⟩ | ⟨_, e⟩
        · exact Or.inl e.symm
        · exact Or.inr e
      by_cases h7 : w = q.2
      · rw [h7]
        exact j1
      · have hw' := Finset.mem_uIcc'.1 hw
        exact i2 w (Finset.mem_uIcc'.2 (by omega))
  · rintro ⟨⟨h3, h4⟩, h5⟩
    have s1 : Relation.ReflTransGen (Linked R) (x, y) (q.1, y) := by
      refine path_int (r := Linked R) (fun z => (z, y)) (a := a) (b := b) ?_ h1 h2 h3 h4
      intro z z1 z2
      have m1 : (z, y) ∈ R := h.mem z z1 (by omega)
      have m2 : (z + 1, y) ∈ R := h.mem (z + 1) (by omega) z2
      refine ⟨⟨m1, m2, Or.inl ⟨rfl, Or.inl rfl⟩, fun e => ?_⟩, ⟨m2, m1, Or.inl ⟨rfl, Or.inr rfl⟩, fun e => ?_⟩⟩
      · have e' : z = z + 1 := e
        omega
      · have e' : z + 1 = z := e
        omega
    have s2 : Relation.ReflTransGen (Linked R) (q.1, y) (q.1, q.2) := by
      refine path_int (r := Linked R) (fun z => (q.1, z)) (a := min y q.2) (b := max y q.2 + 1) ?_
        (by omega) (by omega) (by omega) (by omega)
      intro z z1 z2
      have r1 := h5 z (Finset.mem_uIcc'.2 (by omega))
      have r2 := h5 (z + 1) (Finset.mem_uIcc'.2 (by omega))
      have m1 : (q.1, z) ∈ R := r1.mem q.1 h3 h4
      have m2 : (q.1, z + 1) ∈ R := r2.mem q.1 h3 h4
      have c := not_cut_of_runs r1 r2 h3 h4
      have e1 : min z (z + 1) = z := by omega
      have e2 : min (z + 1) z = z := by omega
      refine ⟨⟨m1, m2, Or.inr ⟨rfl, Or.inl rfl⟩, fun _ => ?_⟩, ⟨m2, m1, Or.inr ⟨rfl, Or.inr rfl⟩, fun _ => ?_⟩⟩
      · show ¬ Cut R q.1 (min z (z + 1))
        rw [e1]
        exact c
      · show ¬ Cut R q.1 (min (z + 1) z)
        rw [e2]
        exact c
    show Relation.ReflTransGen (Linked R) (x, y) (q.1, q.2)
    exact s1.trans s2

/-- **What Partition and Extend do with a cell `p`.** Let `[a, b)` be the columns of the run through `p`. The piece of
`p` is a rectangle `[a, b) × [c, d)`. Extended, it is a rectangle `[a, b) × [c', d')` in `R`, and in the row above it as
well as in the row below it, some cell with a column in `[a, b)` is missing in `R`. -/
theorem heuristic {R : Finset Cell} {p : Cell} (hp : p ∈ R) :
    ∃ a b c d c' d', RowRun R p.2 a b ∧ (a ≤ p.1 ∧ p.1 < b) ∧ (c ≤ p.2 ∧ p.2 < d) ∧ (c' ≤ c ∧ d ≤ d') ∧
      piece R p = ↑(box a b c d) ∧ extend R (piece R p) = ↑(box a b c' d') ∧ box a b c' d' ⊆ R ∧
      (∃ x, (a ≤ x ∧ x < b) ∧ (x, c' - 1) ∉ R) ∧ ∃ x, (a ≤ x ∧ x < b) ∧ (x, d') ∉ R := by
  obtain ⟨x, y⟩ := p
  obtain ⟨B, hB⟩ := exists_bound R
  obtain ⟨a, b, hr, h1, h2⟩ := exists_rowRun hp
  obtain ⟨c, d, c1, d1, _, _, hcd⟩ := exists_stretch (f := fun w => RowRun R w a b) (z₀ := y) (B := B) hr
    (fun w hw => (hB _ (hw.mem x h1 h2)).2)
  obtain ⟨c', d', c1', d1', hc', hd', hcd'⟩ := exists_stretch
    (f := fun w => ∀ z, a ≤ z → z < b → (z, w) ∈ R) (z₀ := y) (B := B) hr.mem (fun w hw => (hB _ (hw x h1 h2)).2)
  have hP : ∀ q : Cell, q ∈ piece R (x, y) ↔ (a ≤ q.1 ∧ q.1 < b) ∧ (c ≤ q.2 ∧ q.2 < d) := fun q =>
    (hr.mem_piece h1 h2 q).trans (and_congr_right fun _ => hcd q.2)
  have hsub : ∀ w, c ≤ w ∧ w < d → c' ≤ w ∧ w < d' := fun w hw =>
    (hcd' w).1 fun v hv => ((hcd w).2 hw v hv).mem
  have hc : c' ≤ c := (hsub c (by omega)).1
  have hd : d ≤ d' := by
    have h3 := (hsub (d - 1) (by omega)).2
    omega
  have hE : ∀ q : Cell, q ∈ extend R (piece R (x, y)) ↔ (a ≤ q.1 ∧ q.1 < b) ∧ (c' ≤ q.2 ∧ q.2 < d') := by
    intro q
    constructor
    · rintro ⟨⟨p, hp1, e⟩, p', hp2, h3⟩
      have k1 := (hP p).1 hp1
      have k2 := (hP p').1 hp2
      rw [e] at k1
      refine ⟨k1.1, (hcd' q.2).1 fun w hw z z1 z2 => ?_⟩
      have hw' := Finset.mem_uIcc'.1 hw
      by_cases k3 : w ∈ Finset.uIcc y p'.2
      · exact (hcd' p'.2).2 (hsub _ k2.2) w k3 z z1 z2
      · have k5 : ¬ (y ≤ w ∧ w ≤ p'.2 ∨ p'.2 ≤ w ∧ w ≤ y) := fun k => k3 (Finset.mem_uIcc'.2 k)
        have k4 : w ∈ Finset.uIcc p'.2 q.2 := Finset.mem_uIcc'.2 (by omega)
        exact h3 w k4 (z, y) ((hP (z, y)).2 ⟨⟨z1, z2⟩, c1, d1⟩)
    · rintro ⟨h3, h4⟩
      refine ⟨⟨(q.1, y), (hP (q.1, y)).2 ⟨h3, c1, d1⟩, rfl⟩, (q.1, y), (hP (q.1, y)).2 ⟨h3, c1, d1⟩, ?_⟩
      intro w hw p' hp'
      have k1 := (hP p').1 hp'
      exact (hcd' q.2).2 h4 w hw p'.1 k1.1.1 k1.1.2
  refine ⟨a, b, c, d, c', d', hr, ⟨h1, h2⟩, ⟨c1, d1⟩, ⟨hc, hd⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext q
    exact (hP q).trans (mem_box (x := q.1) (y := q.2)).symm
  · ext q
    exact (hE q).trans (mem_box (x := q.1) (y := q.2)).symm
  · intro q hq
    have k := (mem_box (x := q.1) (y := q.2)).1 hq
    exact (hcd' q.2).2 k.2 q.2 Finset.right_mem_uIcc q.1 k.1.1 k.1.2
  · by_contra k
    refine hc' fun z z1 z2 => ?_
    by_contra k2
    exact k ⟨z, ⟨z1, z2⟩, k2⟩
  · by_contra k
    refine hd' fun z z1 z2 => ?_
    by_contra k2
    exact k ⟨z, ⟨z1, z2⟩, k2⟩

/-! ## The heuristic yields a cover -/

/-- The rectangles that Partition/Extend yields are rectangles in `R`, and their union is `R`. -/
theorem unionOf_pBar (R : Finset Cell) : UnionOf (partitionExtend R).card R := by
  classical
  have h1 : ∀ S ∈ partitionExtend R, ∃ Q : Finset Cell, IsRect R Q ∧ S = ↑Q := by
    intro S hS
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨a, b, c, d, c', d', _, h2, h3, h4, _, h5, h6, _⟩ := heuristic hp
    exact ⟨box a b c' d', ⟨a, b, c', d', by omega, by omega, rfl, h6⟩, h5⟩
  choose! Q hQ using h1
  refine ⟨fun i => Q ((partitionExtend R).equivFin.symm i).1,
    fun i => (hQ _ ((partitionExtend R).equivFin.symm i).2).1, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨a, b, c, d, c', d', _, h2, h3, h4, _, h5, _⟩ := heuristic hp
    have h6 : extend R (piece R p) ∈ partitionExtend R := Finset.mem_image.2 ⟨p, hp, rfl⟩
    have h7 : p ∈ extend R (piece R p) := by
      rw [h5]
      exact (mem_box (x := p.1) (y := p.2)).2 ⟨h2, by omega⟩
    refine ⟨(partitionExtend R).equivFin ⟨_, h6⟩, ?_⟩
    show p ∈ Q ((partitionExtend R).equivFin.symm ((partitionExtend R).equivFin ⟨_, h6⟩)).1
    rw [Equiv.symm_apply_apply]
    have h8 := (hQ _ h6).2
    have h9 : p ∈ (↑(Q (extend R (piece R p))) : Set Cell) := by
      rw [← h8]
      exact h7
    exact h9
  · rintro ⟨i, hi⟩
    obtain ⟨_, _, _, _, _, _, _, h2⟩ := (hQ _ ((partitionExtend R).equivFin.symm i).2).1
    exact h2 hi

/-- `θ(R) ≤ p̄(R)` -/
theorem theta_le_pBar (R : Finset Cell) : theta R ≤ pBar R := theta_le (unionOf_pBar R)

/-- info: 'RectangleCovers.cut_iff_onChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_iff_onChord

/-- info: 'RectangleCovers.heuristic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heuristic

/-- info: 'RectangleCovers.theta_le_pBar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theta_le_pBar

end RectangleCovers
