module

public import RectangleCovers.DelTime
public import RectangleCovers.DelDouble
public import RectangleCovers.Boxes

/-! # The region of a two-sided plan

These are the statements of Lemma 3.1, for two-sided plans. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.TPlan
variable {P : TPlan}

/-- the cells of the rectangle `i` -/
def rect (P : TPlan) (i : P.I) : Finset Cell := box (P.l i) (P.r i) (P.s i) (P.e i)

theorem rect_subset (i : P.I) : P.rect i ⊆ P.region := fun _ hp =>
  Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hp⟩

/-- The region is a union of `k` rectangles, where `k` is the number of rectangles of the plan. -/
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

/-- The region has no corner contacts: at a corner contact, a start and an end would coincide. -/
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

/-- The region is connected. -/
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
  exact main i j (hP.conn i j) p hi q hj

/-- The region satisfies the conditions in `Block`. In particular, its first and its last row are not full,
because only early or only late rectangles are active there. -/
theorem region_block (hP : P.Good) : Block P.region P.M P.T := by
  have hM := hP.M_pos
  have hT := T_pos hP
  have h0 : ∀ y, (-P.M, y) ∉ P.region := by
    intro y h
    obtain ⟨i, hi, _⟩ := mem_region.1 h
    have h1 := hP.l_mem i
    omega
  obtain ⟨o⟩ := hP.neO
  refine ⟨fun x y h => ?_, ⟨P.pE o, mem_region.2 ⟨P.ear o, ⟨le_rfl, hP.lr _⟩, act_ear hP o⟩⟩,
    ⟨P.pL o, mem_region.2 ⟨P.lat o, ⟨le_rfl, hP.lr _⟩, act_lat hP o⟩⟩, ⟨-P.M, by omega, h0 _⟩, ⟨-P.M, by omega, h0 _⟩⟩
  obtain ⟨i, hi, hi'⟩ := mem_region.1 h
  have h1 := hP.l_mem i
  have h2 := hP.r_mem i
  have h3 := s_mem hP i
  have h4 := e_mem hP i
  have h5 : P.s i ≤ y ∧ y < P.e i := hi'
  omega

theorem region_nonempty (hP : P.Good) : P.region.Nonempty := by
  obtain ⟨x, h⟩ := (region_block hP).first
  exact ⟨_, h⟩

end RectangleCovers.TPlan
