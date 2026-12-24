module

public import RectangleCovers.ThreeBasic
public import RectangleCovers.ThreeRegion

/-! # The regions `S_{m,n}` are connected and have no corner contacts -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Three

/-! ## Connected -/

section Paths
variable {m n t : ℕ}

/-- The cell to the right of the center `z_t`. The other cells of this center are joined to it (`hub_arm`, `hub_five`),
and so is the cell to the right of the next center (`hub_succ`). -/
def hub (m t : ℕ) : Cell := (Z m t + 1, Z m t)

theorem hub_mem_east (hm : 1 ≤ m) : hub m t ∈ armBox m (Z m t) .east := mem_east.2 (by omega)

/-- It is joined to the cell below the center. -/
theorem hub_south (hm : 1 ≤ m) (ht : t < n) : Joined (S m n) (hub m t) (Z m t, Z m t + 1) := by
  have h1 : Joined (S m n) (hub m t) (Z m t + 1, Z m t + 1) :=
    joined_box (five_subset ht (j := 1) (by omega) (by omega) .D) (mem_D.2 (by omega)) (mem_D.2 (by omega))
  have h2 : Joined (S m n) (Z m t + 1, Z m t + 1) (Z m t, Z m t + 1) :=
    joined_box (five_subset ht (j := 1) (by omega) (by omega) .B) (mem_B.2 (by omega)) (mem_B.2 (by omega))
  exact h1.trans h2

/-- It is joined to the cell to the left of the center. -/
theorem hub_west (hm : 1 ≤ m) (ht : t < n) : Joined (S m n) (hub m t) (Z m t - 1, Z m t) := by
  have h2 : Joined (S m n) (Z m t, Z m t + 1) (Z m t - 1, Z m t + 1) :=
    joined_box (five_subset ht (j := 1) (by omega) (by omega) .B) (mem_B.2 (by omega)) (mem_B.2 (by omega))
  have h3 : Joined (S m n) (Z m t - 1, Z m t + 1) (Z m t - 1, Z m t) :=
    joined_box (five_subset ht (j := 1) (by omega) (by omega) .A) (mem_A.2 (by omega)) (mem_A.2 (by omega))
  exact ((hub_south hm ht).trans h2).trans h3

/-- It is joined to the cell above the center. -/
theorem hub_north (hm : 1 ≤ m) (ht : t < n) : Joined (S m n) (hub m t) (Z m t, Z m t - 1) := by
  have h1 : Joined (S m n) (hub m t) (Z m t + 1, Z m t - 1) :=
    joined_box (five_subset ht (j := 1) (by omega) (by omega) .D) (mem_D.2 (by omega)) (mem_D.2 (by omega))
  have h2 : Joined (S m n) (Z m t + 1, Z m t - 1) (Z m t, Z m t - 1) :=
    joined_box (five_subset ht (j := 1) (by omega) (by omega) .E) (mem_E.2 (by omega)) (mem_E.2 (by omega))
  exact h1.trans h2

/-- It is joined to all cells of the arms of its center. -/
theorem hub_arm (hm : 1 ≤ m) (ht : t < n) (a : Arm) {p : Cell} (hp : p ∈ armBox m (Z m t) a) :
    Joined (S m n) (hub m t) p := by
  cases a
  · exact joined_box (arm_subset ht .east) (mem_east.2 (by omega)) hp
  · exact (hub_west hm ht).trans (joined_box (arm_subset ht .west) (mem_west.2 (by omega)) hp)
  · exact (hub_south hm ht).trans (joined_box (arm_subset ht .south) (mem_south.2 (by omega)) hp)
  · exact (hub_north hm ht).trans (joined_box (arm_subset ht .north) (mem_north.2 (by omega)) hp)

/-- It is joined to all cells of the rectangles `A_j`, ..., `E_j` of its center. -/
theorem hub_five (hm : 1 ≤ m) (ht : t < n) {j : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ m) (c : Five) {p : Cell}
    (hp : p ∈ fiveBox m (Z m t) j c) : Joined (S m n) (hub m t) p := by
  cases c
  · exact (hub_west hm ht).trans (joined_box (five_subset ht h1 h2 .A) (mem_A.2 (by omega)) hp)
  · exact (hub_south hm ht).trans (joined_box (five_subset ht h1 h2 .B) (mem_B.2 (by omega)) hp)
  · have h3 : Joined (S m n) (hub m t) (Z m t + 1, Z m t + 1) :=
      joined_box (five_subset ht (j := 1) (by omega) (by omega) .D) (mem_D.2 (by omega)) (mem_D.2 (by omega))
    exact h3.trans (joined_box (five_subset ht h1 h2 .C) (mem_C.2 (by omega)) hp)
  · exact joined_box (five_subset ht h1 h2 .D) (mem_D.2 (by omega)) hp
  · exact (hub_north hm ht).trans (joined_box (five_subset ht h1 h2 .E) (mem_E.2 (by omega)) hp)

/-- It is joined to the cell to the right of the next center: `C_1` of `z_t` and `A_m` of the next center have a common
cell, see (8.2). -/
theorem hub_succ (hm : 1 ≤ m) (ht : t + 1 < n) : Joined (S m n) (hub m t) (hub m (t + 1)) := by
  have e := Z_succ m t
  have h1 : Joined (S m n) (hub m t) (Z m t + 2, Z m t + 2 * m) :=
    hub_five hm (by omega : t < n) (j := 1) (by omega) (by omega) .C (mem_C.2 (by omega))
  have h2 : Joined (S m n) (hub m (t + 1)) (Z m t + 2, Z m t + 2 * m) :=
    hub_five hm ht (j := m) (by omega) (by omega) .A (mem_A.2 (by omega))
  exact h1.trans h2.symm

theorem hub_zero (hm : 1 ≤ m) (ht : t < n) : Joined (S m n) (hub m 0) (hub m t) := by
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih => exact (ih (by omega)).trans (hub_succ hm ht)

/-- `S_{m,n}` is connected. -/
theorem S_connected (hm : 1 ≤ m) : Connected (S m n) := by
  have key : ∀ p ∈ S m n, Joined (S m n) (hub m 0) p := by
    intro p hp
    obtain ⟨t, i, hi⟩ := mem_S_tile.1 hp
    refine (hub_zero hm t.2).trans ?_
    rcases i with a | ⟨j, c⟩
    · exact hub_arm hm t.2 a hi
    · exact hub_five hm t.2 (J_bd j).1 (J_bd j).2 c hi
  intro p hp q hq
  exact (key p hp).symm.trans (key q hq)

/-- `S_{m,n}` is not empty. -/
theorem S_nonempty (hm : 1 ≤ m) (hn : 1 ≤ n) : (S m n).Nonempty :=
  ⟨hub m 0, arm_subset (by omega : 0 < n) .east (hub_mem_east hm)⟩

end Paths

/-! ## No corner contacts

Let `c` and `c'` be two cells of the region that share only a corner. We use coordinates relative to the center of `c`.
So `c` lies in `F`, and `c'` lies in the translate of `F` by `(D, D)`, where `D` is the difference of the two centers. In
the lemmas called `corner1` we have `c = (x, y)` and `c' = (x + 1, y + 1)`, in those called `corner2` we have
`c = (x + 1, y)` and `c' = (x, y + 1)`. They say that one of the other two cells at the corner belongs to `F` or to the
translate, or that the case is impossible. -/

section Corner
variable {m x y D : ℤ}

/-- The coordinates of the cells of `F` lie between `-(s - 1)` and `s`, and `s` occurs only in the last cells `(s, 0)` and
`(0, s)` of two arms. -/
theorem InF.bd (hm : 1 ≤ m) (h : InF m x y) :
    (-(2 * m + 1) ≤ x ∧ x ≤ 2 * m + 2) ∧ (-(2 * m + 1) ≤ y ∧ y ≤ 2 * m + 2) ∧
    (x = 2 * m + 2 → y = 0) ∧ (y = 2 * m + 2 → x = 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;> omega

/-- the first diagonal, `D = 0` -/
theorem corner1_zero (hm : 1 ≤ m) (h : InF m x y) (h' : InF m (x + 1) (y + 1)) :
    InF m (x + 1) y ∨ InF m x (y + 1) := by
  have h0 : ¬ (x = 0 ∧ y = 0) := fun e => (h.1 e.2).1 e.1
  rcases (by omega : x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ 1 ≤ x) with hx | hx | hx | hx
  · left; clear h'; unfold InF at h ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rcases (by omega : y ≤ -1 ∨ y = 0 ∨ 1 ≤ y) with hy | hy | hy
    · left; clear h'; unfold InF at h ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · right; clear h'; unfold InF at h ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · left; clear h'; unfold InF at h ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rcases (by omega : y ≤ -2 ∨ y = -1 ∨ 1 ≤ y) with hy | hy | hy
    · right; clear h'; unfold InF at h ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · left; clear h'; unfold InF at h ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · left; clear h; unfold InF at h' ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rcases (by omega : y ≤ -1 ∨ 0 ≤ y) with hy | hy
    · right; clear h'; unfold InF at h ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · left; clear h; unfold InF at h' ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- the second diagonal, `D = 0` -/
theorem corner2_zero (hm : 1 ≤ m) (h : InF m (x + 1) y) (h' : InF m x (y + 1)) :
    InF m x y ∨ InF m (x + 1) (y + 1) := by
  by_contra hc
  obtain ⟨n1, n2⟩ := not_or.1 hc
  unfold InF at h h' n1 n2
  rcases (by omega : x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ 1 ≤ x) with hx | hx | hx | hx <;>
    rcases (by omega : y ≤ -2 ∨ y = -1 ∨ y = 0 ∨ 1 ≤ y) with hy | hy | hy | hy <;> omega

/-- the first diagonal, `D = s`: `c'` belongs to the next center -/
theorem corner1_next (hm : 1 ≤ m) (hD : D = 2 * m + 2) (h : InF m x y) (h' : InF m (x + 1 - D) (y + 1 - D)) :
    InF m (x + 1) y ∨ InF m x (y + 1) ∨ InF m (x + 1 - D) (y - D) ∨ InF m (x - D) (y + 1 - D) := by
  have b1 := h.bd hm
  have b2 := h'.bd hm
  by_contra hc
  obtain ⟨n1, hc⟩ := not_or.1 hc
  obtain ⟨n2, hc⟩ := not_or.1 hc
  obtain ⟨n3, n4⟩ := not_or.1 hc
  unfold InF at h h' n1 n2 n3 n4
  rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x ≤ 2 * m) ∨ x = 2 * m + 1 ∨ x = 2 * m + 2) with hx | hx | hx | hx <;>
    rcases (by omega : y = 0 ∨ (1 ≤ y ∧ y ≤ 2 * m) ∨ y = 2 * m + 1 ∨ y = 2 * m + 2) with hy | hy | hy | hy <;> omega

/-- The first diagonal, `D = -s`: this is impossible. -/
theorem corner1_before (hm : 1 ≤ m) (hD : D = -(2 * m + 2)) (h : InF m x y) (h' : InF m (x + 1 - D) (y + 1 - D)) :
    False := by
  have b1 := h.bd hm
  have b2 := h'.bd hm
  have h3 := h.2.2.2.1 (by omega) (by omega)
  have h4 := h'.2.2.1 (by omega) (by omega)
  omega

/-- the second diagonal, `D = s` -/
theorem corner2_next (hm : 1 ≤ m) (hD : D = 2 * m + 2) (h : InF m (x + 1) y) (h' : InF m (x - D) (y + 1 - D)) :
    InF m x y ∨ InF m (x + 1) (y + 1) ∨ InF m (x - D) (y - D) ∨ InF m (x + 1 - D) (y + 1 - D) := by
  have b1 := h.bd hm
  have b2 := h'.bd hm
  by_contra hc
  obtain ⟨n1, hc⟩ := not_or.1 hc
  obtain ⟨n2, hc⟩ := not_or.1 hc
  obtain ⟨n3, n4⟩ := not_or.1 hc
  unfold InF at h h' n1 n2 n3 n4
  rcases (by omega : (1 ≤ x ∧ x ≤ 2 * m) ∨ x = 2 * m + 1) with hx | hx <;>
    rcases (by omega : y = 0 ∨ (1 ≤ y ∧ y ≤ 2 * m) ∨ y = 2 * m + 1 ∨ y = 2 * m + 2) with hy | hy | hy | hy <;> omega

/-- the second diagonal, `D = -s`: `c'` belongs to the center before -/
theorem corner2_before (hm : 1 ≤ m) (hD : D = -(2 * m + 2)) (h : InF m (x + 1) y) (h' : InF m (x - D) (y + 1 - D)) :
    InF m x y ∨ InF m (x + 1) (y + 1) ∨ InF m (x - D) (y - D) ∨ InF m (x + 1 - D) (y + 1 - D) := by
  have b1 := h.bd hm
  have b2 := h'.bd hm
  by_contra hc
  obtain ⟨n1, hc⟩ := not_or.1 hc
  obtain ⟨n2, hc⟩ := not_or.1 hc
  obtain ⟨n3, n4⟩ := not_or.1 hc
  unfold InF at h h' n1 n2 n3 n4
  rcases (by omega : x = 0 ∨ x = -1 ∨ x ≤ -2) with hx | hx | hx <;>
    rcases (by omega : y = -1 ∨ y ≤ -2) with hy | hy <;> omega

/-- the first diagonal, for any two centers -/
theorem corner1 (hm : 1 ≤ m) (hD : Off m D) (h : InF m x y) (h' : InF m (x + 1 - D) (y + 1 - D)) :
    InF m (x + 1) y ∨ InF m x (y + 1) ∨ InF m (x + 1 - D) (y - D) ∨ InF m (x - D) (y + 1 - D) := by
  have b1 := h.bd hm
  have b2 := h'.bd hm
  rcases hD with hD | hD | hD | hD | hD
  · subst hD
    rw [sub_zero, sub_zero] at h'
    exact (corner1_zero hm h h').imp id Or.inl
  · exact corner1_next hm hD h h'
  · exact (corner1_before hm hD h h').elim
  · omega
  · omega

/-- the second diagonal, for any two centers -/
theorem corner2 (hm : 1 ≤ m) (hD : Off m D) (h : InF m (x + 1) y) (h' : InF m (x - D) (y + 1 - D)) :
    InF m x y ∨ InF m (x + 1) (y + 1) ∨ InF m (x - D) (y - D) ∨ InF m (x + 1 - D) (y + 1 - D) := by
  have b1 := h.bd hm
  have b2 := h'.bd hm
  rcases hD with hD | hD | hD | hD | hD
  · subst hD
    rw [sub_zero, sub_zero] at h'
    exact (corner2_zero hm h h').imp id Or.inl
  · exact corner2_next hm hD h h'
  · exact corner2_before hm hD h h'
  · omega
  · omega

end Corner

/-- `S_{m,n}` has no corner contacts. -/
theorem S_noCornerContact {m n : ℕ} (hm : 1 ≤ m) : NoCornerContact (S m n) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by omega
  have key : ∀ {t : ℕ}, t < n → ∀ {a b a' b' : ℤ}, InF m a b → a' - Z m t = a → b' - Z m t = b → (a', b') ∈ S m n := by
    intro t ht a b a' b' h e1 e2
    refine (mem_S hm).2 ⟨t, ht, ?_⟩
    rw [e1, e2]
    exact h
  intro x y
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨t, ht, f1⟩ := (mem_S hm).1 h1
    obtain ⟨k, hk, f2⟩ := (mem_S hm).1 h2
    have e1 : x + 1 - Z m k = x - Z m t + 1 - (Z m k - Z m t) := by omega
    have e2 : y + 1 - Z m k = y - Z m t + 1 - (Z m k - Z m t) := by omega
    rw [e1, e2] at f2
    rcases corner1 hm' (Z_off m t k) f1 f2 with h | h | h | h
    · exact h3 (key ht h (by omega) (by omega))
    · exact h4 (key ht h (by omega) (by omega))
    · exact h3 (key hk h (by omega) (by omega))
    · exact h4 (key hk h (by omega) (by omega))
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨t, ht, f1⟩ := (mem_S hm).1 h1
    obtain ⟨k, hk, f2⟩ := (mem_S hm).1 h2
    have e0 : x + 1 - Z m t = x - Z m t + 1 := by omega
    have e1 : x - Z m k = x - Z m t - (Z m k - Z m t) := by omega
    have e2 : y + 1 - Z m k = y - Z m t + 1 - (Z m k - Z m t) := by omega
    rw [e0] at f1
    rw [e1, e2] at f2
    rcases corner2 hm' (Z_off m t k) f1 f2 with h | h | h | h
    · exact h3 (key ht h (by omega) (by omega))
    · exact h4 (key ht h (by omega) (by omega))
    · exact h3 (key hk h (by omega) (by omega))
    · exact h4 (key hk h (by omega) (by omega))

end RectangleCovers.Three
