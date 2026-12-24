module

public import RectangleCovers.DelCells
public import RectangleCovers.Both

/-! # Both directions (Section 6.8)

Let `P` be a region in the columns `-M, ..., M - 1` and the rows `0, ..., T - 1` whose first and last row are
neither empty nor full. `double P M T` consists of `P`, a rectangle below it, and to the right of this rectangle
the region `P` with rows and columns exchanged, as in Section 5. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- What the proof needs to know about `P`. -/
structure Block (P : Finset Cell) (M T : ℤ) : Prop where
  /-- the place of `P` -/
  inside : ∀ x y, (x, y) ∈ P → (-M ≤ x ∧ x < M) ∧ (0 ≤ y ∧ y < T)
  /-- the first row is not empty -/
  first : ∃ x, (x, 0) ∈ P
  /-- the last row is not empty -/
  last : ∃ x, (x, T - 1) ∈ P
  /-- the first row is not full -/
  first_not : ∃ x, (-M ≤ x ∧ x < M) ∧ (x, 0) ∉ P
  /-- the last row is not full -/
  last_not : ∃ x, (-M ≤ x ∧ x < M) ∧ (x, T - 1) ∉ P

/-- the rectangle in the middle, with the columns `-M, ..., M - 1` and the rows `T, ..., T + 2 M` -/
def joint (M T : ℤ) : Finset Cell := box (-M) M T (T + 1 + 2 * M)

/-- `P` with rows and columns exchanged, moved so that it lies to the right of `joint`, in the rows of `joint`
without the first one -/
def turned (P : Finset Cell) (M T : ℤ) : Finset Cell := P.image fun p => (M + p.2, T + 1 + M + p.1)

/-- the union of the three parts -/
def double (P : Finset Cell) (M T : ℤ) : Finset Cell := P ∪ (joint M T ∪ turned P M T)

variable {P R : Finset Cell} {M T : ℤ}

theorem mem_turned {u v : ℤ} : (u, v) ∈ turned P M T ↔ (v - (T + 1 + M), u - M) ∈ P := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hp, e⟩ := Finset.mem_image.1 h
    have e1 : M + y = u := congrArg Prod.fst e
    have e2 : T + 1 + M + x = v := congrArg Prod.snd e
    have e3 : v - (T + 1 + M) = x := by omega
    have e4 : u - M = y := by omega
    rw [e3, e4]
    exact hp
  · intro h
    refine Finset.mem_image.2 ⟨_, h, ?_⟩
    exact Prod.ext (show M + (u - M) = u by omega) (show T + 1 + M + (v - (T + 1 + M)) = v by omega)

theorem mem_double {u v : ℤ} : (u, v) ∈ double P M T ↔
    (u, v) ∈ P ∨ ((-M ≤ u ∧ u < M) ∧ (T ≤ v ∧ v < T + 1 + 2 * M)) ∨ (v - (T + 1 + M), u - M) ∈ P := by
  show (u, v) ∈ P ∪ (joint M T ∪ turned P M T) ↔ _
  rw [Finset.mem_union, Finset.mem_union, mem_turned]
  exact or_congr_right (or_congr_left mem_box)

/-- Let `R` be a region that agrees with `P`, moved by `d` columns and `e` rows, in all rows of the moved `P`.
Suppose that every other row of `R` is full or empty in the columns of the moved `P`. Then the private cells of
`P` give private cells of `R`, with the same runs, moved. -/
theorem Priv.embed {d e : ℤ} (hB : Block P M T)
    (h1 : ∀ x y, 0 ≤ y → y < T → ((x + d, y + e) ∈ R ↔ (x, y) ∈ P))
    (h2 : ∀ x x' y, (y < 0 ∨ T ≤ y) → (-M ≤ x ∧ x < M) → (-M ≤ x' ∧ x' < M) → (x + d, y + e) ∈ R → (x' + d, y + e) ∈ R)
    {x y a b : ℤ} (h : Priv P x y a b) : Priv R (x + d) (y + e) (a + d) (b + d) := by
  obtain ⟨hx, hy⟩ := hB.inside x y h.mem
  have hab := h.run.lt
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, by have := h.left; omega, by have := h.right; omega, ?_⟩
  · intro z z1 z2
    have h3 := (h1 (z - d) y hy.1 hy.2).2 (h.run.mem (z - d) (by omega) (by omega))
    rw [sub_add_cancel] at h3
    exact h3
  · intro h3
    have e1 : a + d - 1 = a - 1 + d := by omega
    rw [e1] at h3
    exact h.run.left ((h1 _ y hy.1 hy.2).1 h3)
  · intro h3
    exact h.run.right ((h1 _ y hy.1 hy.2).1 h3)
  · intro y' a' b' k1 k2 k3 k4
    have k5 := k1.mem (x + d) k2 k3
    have e1 : y' = (y' - e) + e := by omega
    -- the row of the other run is one of the rows of `P`
    have k6 : 0 ≤ y' - e ∧ y' - e < T := by
      by_contra k7
      have k8 : ∀ x', -M ≤ x' ∧ x' < M → (x' + d, y') ∈ R := by
        intro x' hx'
        rw [e1] at k5 ⊢
        exact h2 x x' (y' - e) (by omega) hx hx' k5
      have k9 : a' ≤ -M + d ∧ M + d ≤ b' := by
        refine k1.of_full k2 k3 (a' := -M + d) (b' := M + d) (fun z z1 z2 => ?_) (by omega) (by omega)
        have k10 := k8 (z - d) (by omega)
        rw [sub_add_cancel] at k10
        exact k10
      rcases lt_or_ge (y' - e) 0 with k10 | k10
      · obtain ⟨x0, hx0, hx0'⟩ := hB.first_not
        have k11 := k4 (0 + e) (Finset.mem_uIcc'.2 (by omega)) (x0 + d) (by omega) (by omega)
        exact hx0' ((h1 x0 0 le_rfl (by omega)).1 k11)
      · obtain ⟨x0, hx0, hx0'⟩ := hB.last_not
        have k11 := k4 (T - 1 + e) (Finset.mem_uIcc'.2 (by omega)) (x0 + d) (by omega) (by omega)
        exact hx0' ((h1 x0 (T - 1) (by omega) (by omega)).1 k11)
    have r : RowRun P (y' - e) (a' - d) (b' - d) := by
      have l1 := k1.lt
      refine ⟨by omega, fun z z1 z2 => ?_, fun k7 => ?_, fun k7 => ?_⟩
      · have k7 := k1.mem (z + d) (by omega) (by omega)
        rw [e1] at k7
        exact (h1 z (y' - e) k6.1 k6.2).1 k7
      · have k8 := (h1 _ (y' - e) k6.1 k6.2).2 k7
        have e2 : a' - d - 1 + d = a' - 1 := by omega
        rw [e2, sub_add_cancel] at k8
        exact k1.left k8
      · have k8 := (h1 _ (y' - e) k6.1 k6.2).2 k7
        rw [sub_add_cancel, sub_add_cancel] at k8
        exact k1.right k8
    have k7 := h.alone (y' - e) (a' - d) (b' - d) r (by omega) (by omega) fun w hw z z1 z2 => by
      have hw' := Finset.mem_uIcc'.1 hw
      exact (h1 z w (by omega) (by omega)).1 (k4 (w + e) (Finset.mem_uIcc'.2 (by omega)) (z + d) (by omega) (by omega))
    omega

/-- The private cells of `P` are private in `double P M T`, with the same runs. -/
theorem Priv.in_double (hB : Block P M T) {x y a b : ℤ} (h : Priv P x y a b) : Priv (double P M T) x y a b := by
  have h1 := h.embed (R := double P M T) (d := 0) (e := 0) hB
    (fun x y y1 y2 => by
      rw [add_zero, add_zero, mem_double]
      constructor
      · rintro (h1 | h1 | h1)
        · exact h1
        · omega
        · have h2 := hB.inside _ _ h1
          omega
      · exact Or.inl)
    (fun x x' y hy hx hx' h1 => by
      rw [add_zero, add_zero, mem_double] at h1 ⊢
      rcases h1 with h1 | h1 | h1
      · have h2 := hB.inside _ _ h1
        omega
      · exact Or.inr (Or.inl ⟨hx', h1.2⟩)
      · have h2 := hB.inside _ _ h1
        omega)
  rw [add_zero, add_zero, add_zero, add_zero] at h1
  exact h1

/-- They are also private in this region with rows and columns exchanged, after a move. -/
theorem Priv.in_transpose (hB : Block P M T) {x y a b : ℤ} (h : Priv P x y a b) :
    Priv (transpose (double P M T)) (x + (T + 1 + M)) (y + M) (a + (T + 1 + M)) (b + (T + 1 + M)) := by
  refine h.embed hB (fun x y y1 y2 => ?_) (fun x x' y hy hx hx' h1 => ?_)
  · rw [mem_transpose, mem_double, add_sub_cancel_right, add_sub_cancel_right]
    constructor
    · rintro (h1 | h1 | h1)
      · have h2 := hB.inside _ _ h1
        omega
      · omega
      · exact h1
    · exact fun h1 => Or.inr (Or.inr h1)
  · rw [mem_transpose, mem_double] at h1 ⊢
    rcases h1 with h1 | h1 | h1
    · have h2 := hB.inside _ _ h1
      omega
    · exact Or.inr (Or.inl ⟨h1.1, by omega⟩)
    · have h2 := hB.inside _ _ h1
      omega

/-! ## Rectangles, connectedness, corners -/

/-- A union of rectangles that are numbered by a finite type `ι` is a union of `|ι|` rectangles. -/
theorem unionOf_of_fintype {ι : Type} [Fintype ι] (Q : ι → Finset Cell) (h1 : ∀ i, IsRect R (Q i))
    (h2 : ∀ p, p ∈ R ↔ ∃ i, p ∈ Q i) : UnionOf (Fintype.card ι) R := by
  refine ⟨fun k => Q ((Fintype.equivFin ι).symm k), fun k => h1 _, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := (h2 p).1 hp
    refine ⟨Fintype.equivFin ι i, ?_⟩
    show p ∈ Q ((Fintype.equivFin ι).symm (Fintype.equivFin ι i))
    rw [Equiv.symm_apply_apply]
    exact hi
  · rintro ⟨k, hk⟩
    exact (h2 p).2 ⟨_, hk⟩

/-- If `P` is a union of `k` rectangles, then `double P M T` is a union of `2 k + 1` rectangles. -/
theorem double_unionOf (hM : 0 < M) {k : ℕ} (h : UnionOf k P) : UnionOf (2 * k + 1) (double P M T) := by
  obtain ⟨Q, h1, h2⟩ := h
  have e : Fintype.card (Fin k ⊕ Fin k ⊕ Unit) = 2 * k + 1 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  rw [← e]
  refine unionOf_of_fintype (fun i => i.elim Q fun j => j.elim (fun n => turned (Q n) M T) fun _ => joint M T) ?_ ?_
  · rintro (i | i | i)
    · obtain ⟨a, b, c, d, k1, k2, k3, k4⟩ := h1 i
      exact ⟨a, b, c, d, k1, k2, k3, k4.trans Finset.subset_union_left⟩
    · obtain ⟨a, b, c, d, k1, k2, k3, k4⟩ := h1 i
      refine ⟨M + c, M + d, T + 1 + M + a, T + 1 + M + b, by omega, by omega, ?_, ?_⟩
      · ext ⟨u, v⟩
        show (u, v) ∈ turned (Q i) M T ↔ _
        rw [mem_turned, k3, mem_box, mem_box]
        omega
      · rintro ⟨u, v⟩ hp
        have hp' : (u, v) ∈ turned (Q i) M T := hp
        exact mem_double.2 (Or.inr (Or.inr (k4 (mem_turned.1 hp'))))
    · refine ⟨-M, M, T, T + 1 + 2 * M, by omega, by omega, rfl, ?_⟩
      exact Finset.subset_union_left.trans Finset.subset_union_right
  · rintro ⟨u, v⟩
    rw [mem_double]
    constructor
    · rintro (h3 | h3 | h3)
      · obtain ⟨i, hi⟩ := (h2 _).1 h3
        exact ⟨Sum.inl i, hi⟩
      · exact ⟨Sum.inr (Sum.inr ()), mem_box.2 h3⟩
      · obtain ⟨i, hi⟩ := (h2 _).1 h3
        exact ⟨Sum.inr (Sum.inl i), mem_turned.2 hi⟩
    · rintro ⟨i | i | i, hi⟩
      · exact Or.inl ((h2 _).2 ⟨i, hi⟩)
      · have hi' : (u, v) ∈ turned (Q i) M T := hi
        exact Or.inr (Or.inr ((h2 _).2 ⟨i, mem_turned.1 hi'⟩))
      · exact Or.inr (Or.inl (mem_box.1 hi))

/-- If `P` is connected, then so is `double P M T`. -/
theorem double_connected (hB : Block P M T) (h : Connected P) : Connected (double P M T) := by
  have sP : ∀ p ∈ P, p ∈ double P M T := fun p hp => Finset.subset_union_left hp
  have sJ : ∀ p ∈ joint M T, p ∈ double P M T := fun p hp =>
    Finset.subset_union_right (Finset.subset_union_left hp)
  have sT : ∀ p ∈ turned P M T, p ∈ double P M T := fun p hp =>
    Finset.subset_union_right (Finset.subset_union_right hp)
  obtain ⟨x0, h0⟩ := hB.first
  obtain ⟨x1, h1⟩ := hB.last
  have b0 := hB.inside _ _ h0
  have b1 := hB.inside _ _ h1
  have mJ : ∀ u v, (-M ≤ u ∧ u < M) → (T ≤ v ∧ v < T + 1 + 2 * M) → (u, v) ∈ joint M T := fun u v hu hv => mem_box.2 ⟨hu, hv⟩
  have cJ : ∀ p ∈ joint M T, ∀ q ∈ joint M T,
      Relation.ReflTransGen (fun u v => u ∈ double P M T ∧ v ∈ double P M T ∧ NextTo u v) p q := fun p hp q hq =>
    path_mono (fun u v k => ⟨sJ u k.1, sJ v k.2.1, k.2.2⟩) (box_connected _ _ _ _ p hp q hq)
  have cP : ∀ p ∈ P, ∀ q ∈ P,
      Relation.ReflTransGen (fun u v => u ∈ double P M T ∧ v ∈ double P M T ∧ NextTo u v) p q := fun p hp q hq =>
    path_mono (fun u v k => ⟨sP u k.1, sP v k.2.1, k.2.2⟩) (h p hp q hq)
  have cT : ∀ p ∈ turned P M T, ∀ q ∈ turned P M T,
      Relation.ReflTransGen (fun u v => u ∈ double P M T ∧ v ∈ double P M T ∧ NextTo u v) p q := by
    intro p hp q hq
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    refine Relation.ReflTransGen.lift (fun p : Cell => (M + p.2, T + 1 + M + p.1)) (fun u v k => ?_) _ _ (h p' hp' q' hq')
    obtain ⟨k1, k2, k3⟩ := k
    refine ⟨sT _ (Finset.mem_image.2 ⟨u, k1, rfl⟩), sT _ (Finset.mem_image.2 ⟨v, k2, rfl⟩), ?_⟩
    rcases k3 with ⟨k4, k5⟩ | ⟨k4, k5⟩
    · refine Or.inr ⟨?_, ?_⟩
      · show M + u.2 = M + v.2
        omega
      · show T + 1 + M + v.1 = T + 1 + M + u.1 + 1 ∨ T + 1 + M + u.1 = T + 1 + M + v.1 + 1
        omega
    · refine Or.inl ⟨?_, ?_⟩
      · show T + 1 + M + u.1 = T + 1 + M + v.1
        omega
      · show M + v.2 = M + u.2 + 1 ∨ M + u.2 = M + v.2 + 1
        omega
  -- three cells through which the parts are connected
  have g : (x1, T) ∈ joint M T := mJ _ _ (by omega) (by omega)
  have g' : (M - 1, T + 1 + M + x0) ∈ joint M T := mJ _ _ (by omega) (by omega)
  have g2 : (M + 0, T + 1 + M + x0) ∈ turned P M T := Finset.mem_image.2 ⟨(x0, 0), h0, rfl⟩
  have n1 : NextTo (x1, T - 1) (x1, T) := Or.inr ⟨rfl, Or.inl (show T = T - 1 + 1 by omega)⟩
  have n2 : NextTo (M + 0, T + 1 + M + x0) (M - 1, T + 1 + M + x0) :=
    Or.inl ⟨rfl, Or.inr (show M + 0 = M - 1 + 1 by omega)⟩
  have key : ∀ p ∈ double P M T,
      Relation.ReflTransGen (fun u v => u ∈ double P M T ∧ v ∈ double P M T ∧ NextTo u v) p (x1, T) ∧
      Relation.ReflTransGen (fun u v => u ∈ double P M T ∧ v ∈ double P M T ∧ NextTo u v) (x1, T) p := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact ⟨(cP p hp _ h1).tail ⟨sP _ h1, sJ _ g, n1⟩,
        Relation.ReflTransGen.head ⟨sJ _ g, sP _ h1, nextTo_symm n1⟩ (cP _ h1 p hp)⟩
    · rcases Finset.mem_union.1 hp with hp | hp
      · exact ⟨cJ p hp _ g, cJ _ g p hp⟩
      · exact ⟨((cT p hp _ g2).tail ⟨sT _ g2, sJ _ g', n2⟩).trans (cJ _ g' _ g),
          (cJ _ g _ g').trans (Relation.ReflTransGen.head ⟨sJ _ g', sT _ g2, nextTo_symm n2⟩ (cT _ g2 p hp))⟩
  intro p hp q hq
  exact (key p hp).1.trans (key q hq).2

/-- If `P` has no corner contacts, then neither has `double P M T`. -/
theorem double_noCornerContact (hB : Block P M T) (h : NoCornerContact P) : NoCornerContact (double P M T) := by
  intro x y
  have b1 := hB.inside
  have e1 : y + 1 - (T + 1 + M) = y - (T + 1 + M) + 1 := by omega
  have e2 : x + 1 - M = x - M + 1 := by omega
  have k1 := h x y
  have k2 := h (y - (T + 1 + M)) (x - M)
  simp only [mem_double, e1, e2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨h3, h3', h3''⟩ := not_or.1 h3 |>.imp_right not_or.1
    obtain ⟨h4, h4', h4''⟩ := not_or.1 h4 |>.imp_right not_or.1
    rcases h1 with h1 | h1 | h1
    · have a1 := b1 _ _ h1
      rcases h2 with h2 | h2 | h2
      · exact k1.1 ⟨h1, h2, h3, h4⟩
      · omega
      · have a2 := b1 _ _ h2
        omega
    · rcases h2 with h2 | h2 | h2
      · have a2 := b1 _ _ h2
        omega
      · omega
      · have a2 := b1 _ _ h2
        omega
    · have a1 := b1 _ _ h1
      rcases h2 with h2 | h2 | h2
      · have a2 := b1 _ _ h2
        omega
      · omega
      · exact k2.1 ⟨h1, h2, h4'', h3''⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨h3, h3', h3''⟩ := not_or.1 h3 |>.imp_right not_or.1
    obtain ⟨h4, h4', h4''⟩ := not_or.1 h4 |>.imp_right not_or.1
    rcases h1 with h1 | h1 | h1
    · have a1 := b1 _ _ h1
      rcases h2 with h2 | h2 | h2
      · exact k1.2 ⟨h1, h2, h3, h4⟩
      · omega
      · have a2 := b1 _ _ h2
        omega
    · rcases h2 with h2 | h2 | h2
      · have a2 := b1 _ _ h2
        omega
      · omega
      · have a2 := b1 _ _ h2
        omega
    · have a1 := b1 _ _ h1
      rcases h2 with h2 | h2 | h2
      · have a2 := b1 _ _ h2
        omega
      · omega
      · exact k2.2 ⟨h2, h1, h3'', h4''⟩

end RectangleCovers
