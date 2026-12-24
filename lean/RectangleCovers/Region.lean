module

public import RectangleCovers.Boxes
public import RectangleCovers.Cells
public import RectangleCovers.Runs

/-! # The region of a plan (Lemma 3.1) -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Plan
variable {P : Plan}

/-- The cell `(x, y)` belongs to the region if and only if some rectangle that is active in state `y` covers
the column `x`. -/
theorem mem_region {x y : ℤ} : (x, y) ∈ P.region ↔ ∃ i, (P.l i ≤ x ∧ x < P.r i) ∧ P.Act y i := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
    exact ⟨i, mem_box.1 hi⟩
  · rintro ⟨i, hi⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, mem_box.2 hi⟩

/-- A run of the plan in state `σ` is a run of the region in row `σ`. -/
theorem Run.rowRun (hP : P.Good) {σ a b : ℤ} (h : P.Run σ a b) : RowRun P.region σ a b := by
  have hab := h.lt
  refine ⟨h.lt, ?_, ?_, ?_⟩
  · intro x h1 h2
    obtain ⟨i, hi, i1, i2⟩ := h.cover hP h1 h2
    exact mem_region.2 ⟨i, ⟨i1, i2⟩, hi⟩
  · intro h1
    obtain ⟨i, ⟨i1, i2⟩, hi⟩ := mem_region.1 h1
    have h2 := h.apart i hi
    omega
  · intro h1
    obtain ⟨i, ⟨i1, i2⟩, hi⟩ := mem_region.1 h1
    have h2 := h.apart i hi
    omega

/-- Lemma 3.1(a), second part: `p̄(R) ≥ |D(P)|`. -/
theorem card_D_le_pBar (hP : P.Good) : P.D.card ≤ pBar P.region :=
  card_le_pBar P.D fun _ hz => ((mem_D hP).1 hz).imp fun _ h => h.rowRun hP

/-- the cells of the rectangle `i` -/
def rect (P : Plan) (i : P.I) : Finset Cell := box (P.l i) (P.r i) (P.s i) (P.e i)

theorem rect_subset (i : P.I) : P.rect i ⊆ P.region := fun _ hp =>
  Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hp⟩

/-- Lemma 3.1(a), first part: the region is a union of as many rectangles as the plan has. -/
theorem region_unionOf (hP : P.Good) : UnionOf (Fintype.card P.I) P.region := by
  refine ⟨fun k => P.rect ((Fintype.equivFin P.I).symm k), fun k => ?_, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · exact ⟨_, _, _, _, hP.lr _, hP.se _, rfl, rect_subset _⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hp
    refine ⟨Fintype.equivFin P.I i, ?_⟩
    show p ∈ P.rect ((Fintype.equivFin P.I).symm (Fintype.equivFin P.I i))
    rw [Equiv.symm_apply_apply]
    exact hi
  · rintro ⟨k, hk⟩
    exact rect_subset _ hk

theorem region_nonempty (hP : P.Good) : P.region.Nonempty := by
  obtain ⟨o⟩ := hP.neO
  exact ⟨(P.l (P.opn o), P.s (P.opn o)), mem_region.2 ⟨P.opn o, ⟨le_rfl, hP.lr _⟩, le_rfl, hP.se _⟩⟩

/-- Lemma 3.1(b): the region has no corner contacts. At a corner contact, one rectangle would end where another
one starts. -/
theorem region_noCornerContact (hP : P.Good) : NoCornerContact P.region := by
  intro x y
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨i, hi, i3⟩ := mem_region.1 h1
    obtain ⟨j, hj, j3⟩ := mem_region.1 h2
    have i4 : P.s i ≤ y ∧ y < P.e i := i3
    have j4 : P.s j ≤ y + 1 ∧ y + 1 < P.e j := j3
    have i5 : ¬ (P.s i ≤ y + 1 ∧ y + 1 < P.e i) := fun h => h4 (mem_region.2 ⟨i, hi, h⟩)
    have j5 : ¬ (P.s j ≤ y ∧ y < P.e j) := fun h => h3 (mem_region.2 ⟨j, hj, h⟩)
    have h5 := hP.events j i
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨i, hi, i3⟩ := mem_region.1 h1
    obtain ⟨j, hj, j3⟩ := mem_region.1 h2
    have i4 : P.s i ≤ y ∧ y < P.e i := i3
    have j4 : P.s j ≤ y + 1 ∧ y + 1 < P.e j := j3
    have i5 : ¬ (P.s i ≤ y + 1 ∧ y + 1 < P.e i) := fun h => h4 (mem_region.2 ⟨i, hi, h⟩)
    have j5 : ¬ (P.s j ≤ y ∧ y < P.e j) := fun h => h3 (mem_region.2 ⟨j, hj, h⟩)
    have h5 := hP.events j i
    omega

/-- Two rectangles that meet have a common cell. -/
theorem Meet.common (hP : P.Good) {i j : P.I} (h : P.Meet i j) : ∃ p, p ∈ P.rect i ∧ p ∈ P.rect j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 := hP.lr i
  have a2 := hP.lr j
  have a3 := hP.se i
  have a4 := hP.se j
  exact ⟨(max (P.l i) (P.l j), max (P.s i) (P.s j)), mem_box.2 (by omega), mem_box.2 (by omega)⟩

/-- Lemma 3.1(c): the region is connected, because of (H5). -/
theorem region_connected (hP : P.Good) : Connected P.region := by
  have inside : ∀ i, ∀ p ∈ P.rect i, ∀ q ∈ P.rect i,
      Relation.ReflTransGen (fun u v => u ∈ P.region ∧ v ∈ P.region ∧ NextTo u v) p q := by
    intro i p hp q hq
    exact path_mono (fun u v h => ⟨rect_subset i h.1, rect_subset i h.2.1, h.2.2⟩)
      (box_connected _ _ _ _ p hp q hq)
  have main : ∀ i j, Relation.ReflTransGen P.Meet i j → ∀ p ∈ P.rect i, ∀ q ∈ P.rect j,
      Relation.ReflTransGen (fun u v => u ∈ P.region ∧ v ∈ P.region ∧ NextTo u v) p q := by
    intro i j hij
    induction hij with
    | refl => exact inside i
    | tail _ h2 ih =>
      intro p hp q hq
      obtain ⟨m, m1, m2⟩ := h2.common hP
      exact (ih p hp m m1).trans (inside _ m m2 q hq)
  intro p hp q hq
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hp
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hq
  exact main i j (hP.h5 i j) p hi q hj

end RectangleCovers.Plan
