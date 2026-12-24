module

public import RectangleCovers.ThreeMain

/-! # The words of `ThreeStatement` and the regions `S_{m,n}` compared with the paper; `θ/α` is close to `3/2`

The proof of Theorem 1.3 does not need this file.
* `together_iff`: two cells lie in a common rectangle in `R` if and only if the box that they span is contained in `R`.
  So an antirectangle is what the paper says (`isAnti_iff`), and `α ≤ θ` (`alpha_le_theta`).
* `mem_S_paper`: the region `S m n` of the proof is the region `S_{m,n}` of Section 8.1.
* `closeToThreeHalves`: `θ/α` can be arbitrarily close to `3/2`, and it is smaller than `3/2` for these regions. This is
  the theorem `close_to_three_halves` in `Solution.lean`. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-! ## Two cells in a common rectangle -/

/-- The box spanned by the cells `p` and `q` (Section 1.1). -/
def spanned (p q : Cell) : Finset Cell :=
  box (min p.1 q.1) (max p.1 q.1 + 1) (min p.2 q.2) (max p.2 q.2 + 1)

theorem mem_spanned {x y a b c d : ℤ} : (x, y) ∈ spanned (a, b) (c, d) ↔
    (min a c ≤ x ∧ x < max a c + 1) ∧ (min b d ≤ y ∧ y < max b d + 1) := by
  unfold spanned
  exact mem_box

/-- It is contained in every box that contains both cells. -/
theorem spanned_subset {a b c d : ℤ} {p q : Cell} (hp : p ∈ box a b c d) (hq : q ∈ box a b c d) :
    spanned p q ⊆ box a b c d := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  have h1 := mem_box.1 hp
  have h2 := mem_box.1 hq
  rintro ⟨u, v⟩ hr
  have h3 := mem_spanned.1 hr
  exact mem_box.2 (by omega)

/-- Two cells lie in a common rectangle in `R` if and only if the box that they span is contained in `R`. -/
theorem together_iff {R : Finset Cell} {p q : Cell} :
    (∃ Q, IsRect R Q ∧ p ∈ Q ∧ q ∈ Q) ↔ spanned p q ⊆ R := by
  constructor
  · rintro ⟨Q, ⟨a, b, c, d, _, _, rfl, hs⟩, hp, hq⟩
    intro r hr
    exact hs (spanned_subset hp hq hr)
  · intro h
    obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := q
    exact ⟨spanned (x, y) (x', y'),
      ⟨min x x', max x x' + 1, min y y', max y y' + 1, by omega, by omega, rfl, h⟩,
      mem_spanned.2 (by omega), mem_spanned.2 (by omega)⟩

/-- A set `A` of cells of `R` is an antirectangle if and only if for any two of its cells, the box that they span contains
a cell outside `R`. -/
theorem isAnti_iff {R A : Finset Cell} : IsAnti R A ↔
    A ⊆ R ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∃ r ∈ spanned p q, r ∉ R := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun p hp q hq hne => ?_⟩
    by_contra h
    refine h2 p hp q hq hne (together_iff.2 fun r hr => ?_)
    by_contra h3
    exact h ⟨r, hr, h3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun p hp q hq hne h => ?_⟩
    obtain ⟨r, hr, h3⟩ := h2 p hp q hq hne
    exact h3 (together_iff.1 h hr)

/-! ## `α ≤ θ` -/

/-- `α(R) ≤ θ(R)` for every set `R` of cells. -/
theorem alpha_le_theta (R : Finset Cell) : alpha R ≤ theta R := by
  classical
  obtain ⟨A, hA, e⟩ := exists_anti R
  obtain ⟨Q, hQ, hS⟩ := unionOf_theta R
  rw [← e]
  generalize theta R = k at Q hQ hS ⊢
  have h1 : A ⊆ (Finset.univ : Finset (Fin k)).biUnion fun i => A.filter fun p => p ∈ Q i := by
    intro p hp
    obtain ⟨i, hi⟩ := (hS p).1 (hA.1 hp)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have h2 : ((Finset.univ : Finset (Fin k)).biUnion fun i => A.filter fun p => p ∈ Q i).card ≤
      (Finset.univ : Finset (Fin k)).card * 1 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => ?_
    refine hA.card_rect (hQ i) (Finset.filter_subset _ _) ?_
    intro p hp
    exact (Finset.mem_filter.1 hp).2
  rw [Finset.card_univ, Fintype.card_fin, Nat.mul_one] at h2
  exact (Finset.card_le_card h1).trans h2

/-- For a rectangle, `θ = α = 1`. -/
theorem box_one {a b c d : ℤ} (h1 : a < b) (h2 : c < d) :
    theta (box a b c d) = 1 ∧ alpha (box a b c d) = 1 := by
  have hr : IsRect (box a b c d) (box a b c d) := ⟨a, b, c, d, h1, h2, rfl, Finset.Subset.refl _⟩
  have h3 : theta (box a b c d) ≤ 1 :=
    theta_le ⟨fun _ => box a b c d, fun _ => hr, fun p => ⟨fun hp => ⟨0, hp⟩, fun ⟨_, hp⟩ => hp⟩⟩
  have hp : (a, c) ∈ box a b c d := mem_box.2 (by omega)
  have h4 : IsAnti (box a b c d) {(a, c)} := by
    constructor
    · intro q hq
      rw [Finset.mem_singleton.1 hq]
      exact hp
    · intro p hp q hq hne
      exact absurd ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm) hne
  have h5 := le_alpha h4
  rw [Finset.card_singleton] at h5
  have h6 := alpha_le_theta (box a b c d)
  omega

/-! ## The region in the words of the paper -/

namespace Three

/-- `(x, y)` belongs to `[a, b] × [c, d]`, with `b` and `d` included. -/
def Within (a b c d x y : ℤ) : Prop := (a ≤ x ∧ x ≤ b) ∧ (c ≤ y ∧ y ≤ d)

theorem within_iff {a b c d x y : ℤ} : Within a b c d x y ↔ (a ≤ x ∧ x ≤ b) ∧ (c ≤ y ∧ y ≤ d) := Iff.rfl

/-- `(x, y)` belongs to the region `F` of the paper: with `s = 2m + 2`, `a_j = 2j` and `b_j = s - 2j` it lies in one of the
rectangles `A_j`, `B_j`, `C_j`, `D_j`, `E_j`, `1 ≤ j ≤ m`, or in one of the four arms. -/
def PaperF (m : ℕ) (x y : ℤ) : Prop :=
  ∃ s : ℤ, s = 2 * m + 2 ∧
    ((∃ j a b : ℤ, (1 ≤ j ∧ j ≤ m) ∧ a = 2 * j ∧ b = s - 2 * j ∧
      (Within (-a) (-1) (-b) (b - 1) x y ∨ Within (-a) a 1 (b - 1) x y ∨ Within 1 a 1 b x y ∨
        Within 1 (a - 1) (-b) b x y ∨ Within (-a) (a - 1) (-b) (-1) x y)) ∨
    Within 1 s 0 0 x y ∨ Within (-(s - 1)) (-1) 0 0 x y ∨ Within 0 0 1 s x y ∨ Within 0 0 (-(s - 1)) (-1) x y)

/-- the same as `mem_S_paper`, with `Z m t` for the coordinate `t s` of the center -/
theorem mem_S_Z {m n : ℕ} {x y : ℤ} :
    (x, y) ∈ S m n ↔ ∃ t : ℕ, t < n ∧ PaperF m (x - Z m t) (y - Z m t) := by
  constructor
  · intro h
    obtain ⟨t, i, hi⟩ := mem_S_tile.1 h
    refine ⟨t, t.2, ?_⟩
    unfold PaperF
    rcases i with a | ⟨j, c⟩
    · refine ⟨2 * m + 2, rfl, Or.inr ?_⟩
      cases a
      · have h' : (x, y) ∈ armBox m (Z m t) .east := hi
        have h2 := mem_east.1 h'
        exact Or.inl (within_iff.2 (by omega))
      · have h' : (x, y) ∈ armBox m (Z m t) .west := hi
        have h2 := mem_west.1 h'
        exact Or.inr (Or.inl (within_iff.2 (by omega)))
      · have h' : (x, y) ∈ armBox m (Z m t) .south := hi
        have h2 := mem_south.1 h'
        exact Or.inr (Or.inr (Or.inl (within_iff.2 (by omega))))
      · have h' : (x, y) ∈ armBox m (Z m t) .north := hi
        have h2 := mem_north.1 h'
        exact Or.inr (Or.inr (Or.inr (within_iff.2 (by omega))))
    · refine ⟨2 * m + 2, rfl, Or.inl ⟨J j, 2 * J j, 2 * m + 2 - 2 * J j, J_bd j, rfl, rfl, ?_⟩⟩
      cases c
      · have h' : (x, y) ∈ fiveBox m (Z m t) (J j) .A := hi
        have h2 := mem_A.1 h'
        exact Or.inl (within_iff.2 (by omega))
      · have h' : (x, y) ∈ fiveBox m (Z m t) (J j) .B := hi
        have h2 := mem_B.1 h'
        exact Or.inr (Or.inl (within_iff.2 (by omega)))
      · have h' : (x, y) ∈ fiveBox m (Z m t) (J j) .C := hi
        have h2 := mem_C.1 h'
        exact Or.inr (Or.inr (Or.inl (within_iff.2 (by omega))))
      · have h' : (x, y) ∈ fiveBox m (Z m t) (J j) .D := hi
        have h2 := mem_D.1 h'
        exact Or.inr (Or.inr (Or.inr (Or.inl (within_iff.2 (by omega)))))
      · have h' : (x, y) ∈ fiveBox m (Z m t) (J j) .E := hi
        have h2 := mem_E.1 h'
        exact Or.inr (Or.inr (Or.inr (Or.inr (within_iff.2 (by omega)))))
  · rintro ⟨t, ht, s, rfl, h⟩
    rcases h with ⟨j, a, b, hj, rfl, rfl, h⟩ | h | h | h | h
    · rcases h with h | h | h | h | h
      · have h2 := within_iff.1 h
        exact five_subset ht hj.1 hj.2 .A (mem_A.2 (by omega))
      · have h2 := within_iff.1 h
        exact five_subset ht hj.1 hj.2 .B (mem_B.2 (by omega))
      · have h2 := within_iff.1 h
        exact five_subset ht hj.1 hj.2 .C (mem_C.2 (by omega))
      · have h2 := within_iff.1 h
        exact five_subset ht hj.1 hj.2 .D (mem_D.2 (by omega))
      · have h2 := within_iff.1 h
        exact five_subset ht hj.1 hj.2 .E (mem_E.2 (by omega))
    · have h2 := within_iff.1 h
      exact arm_subset ht .east (mem_east.2 (by omega))
    · have h2 := within_iff.1 h
      exact arm_subset ht .west (mem_west.2 (by omega))
    · have h2 := within_iff.1 h
      exact arm_subset ht .south (mem_south.2 (by omega))
    · have h2 := within_iff.1 h
      exact arm_subset ht .north (mem_north.2 (by omega))

/-- **The region `S m n` of the proof is the region `S_{m,n}` of the paper**: the union of the translates of `F` by
`(t s, t s)`, `0 ≤ t < n`, where `s = 2m + 2`. -/
theorem mem_S_paper {m n : ℕ} {x y : ℤ} : (x, y) ∈ S m n ↔
    ∃ t : ℕ, t < n ∧ PaperF m (x - (t : ℤ) * (2 * (m : ℤ) + 2)) (y - (t : ℤ) * (2 * (m : ℤ) + 2)) := mem_S_Z

end Three

/-! ## The ratio `θ/α` -/

/-- `θ/α < 3/2` for all regions `S_{m,n}`. -/
theorem ratio_S {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : 0 < alpha (Three.S m n) ∧
    (theta (Three.S m n) : ℚ) / (alpha (Three.S m n) : ℚ) < 3 / 2 := by
  have h1 : 0 < alpha (Three.S m n) := by
    rw [alpha_S hm hn]
    omega
  have h2 : 2 * theta (Three.S m n) < 3 * alpha (Three.S m n) := by
    rw [theta_S hm, alpha_S hm hn]
    have e1 : 2 * (n * (3 * m + 4)) = 6 * (n * m) + 8 * n := by ring
    have e2 : 3 * (n * (2 * m + 4) + m) = 6 * (n * m) + 12 * n + 3 * m := by ring
    omega
  have h3 : (0 : ℚ) < (alpha (Three.S m n) : ℚ) := Nat.cast_pos.2 h1
  have h4 : ((2 * theta (Three.S m n) : ℕ) : ℚ) < ((3 * alpha (Three.S m n) : ℕ) : ℚ) := Nat.cast_lt.2 h2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h4
  refine ⟨h1, ?_⟩
  rw [div_lt_iff₀ h3]
  linarith

/-- For `n = m` the ratio is `(3m+4)/(2m+5)`. -/
theorem ratio_diag {m : ℕ} (hm : 1 ≤ m) : (theta (Three.S m m) : ℚ) / (alpha (Three.S m m) : ℚ) =
    (3 * (m : ℚ) + 4) / (2 * (m : ℚ) + 5) := by
  have h1 : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 hm
  have e4 : (theta (Three.S m m) : ℚ) = (m : ℚ) * (3 * (m : ℚ) + 4) := by rw [theta_S hm]; push_cast; ring
  have e5 : (alpha (Three.S m m) : ℚ) = (m : ℚ) * (2 * (m : ℚ) + 5) := by rw [alpha_S hm hm]; push_cast; ring
  rw [e4, e5]
  exact mul_div_mul_left _ _ (ne_of_gt h1)

/-- **`θ/α` can be arbitrarily close to `3/2`.** For every `ε > 0` there is a connected region without corner contacts with
`3/2 - ε < θ/α < 3/2`, namely `S_{m,m}` for `m > 2/ε`. -/
theorem closeToThreeHalves : ∀ ε : ℚ, 0 < ε → ∃ R : Finset Cell, R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧
    0 < alpha R ∧ 3 / 2 - ε < (theta R : ℚ) / (alpha R : ℚ) ∧ (theta R : ℚ) / (alpha R : ℚ) < 3 / 2 := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have h0 : (0 : ℚ) < 2 / ε := by positivity
  have h1 : (0 : ℚ) < (m : ℚ) := h0.trans hm
  have h2 : 1 ≤ m := Nat.cast_pos.1 h1
  have h3 : 2 < (m : ℚ) * ε := (div_lt_iff₀ hε).1 hm
  have h4 := ratio_S h2 h2
  refine ⟨Three.S m m, Three.S_nonempty h2 h2, Three.S_connected h2, Three.S_noCornerContact h2, h4.1, ?_, h4.2⟩
  have h5 : (0 : ℚ) < 2 * (m : ℚ) + 5 := by positivity
  rw [ratio_diag h2, lt_div_iff₀ h5]
  have e : (3 / 2 - ε) * (2 * (m : ℚ) + 5) = 3 * (m : ℚ) + 15 / 2 - 2 * ((m : ℚ) * ε) - 5 * ε := by ring
  rw [e]
  linarith

/-- Two examples: `m = 1`, `n = 2`, and the region with `m = 3`, `n = 6` that the introduction of the paper mentions. -/
example : theta (Three.S 1 2) = 14 ∧ alpha (Three.S 1 2) = 13 :=
  ⟨theta_S (m := 1) (n := 2) (by decide), alpha_S (m := 1) (n := 2) (by decide) (by decide)⟩
example : theta (Three.S 3 6) = 78 ∧ alpha (Three.S 3 6) = 63 :=
  ⟨theta_S (m := 3) (n := 6) (by decide), alpha_S (m := 3) (n := 6) (by decide) (by decide)⟩

/-- info: 'RectangleCovers.isAnti_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isAnti_iff

/-- info: 'RectangleCovers.alpha_le_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alpha_le_theta

/-- info: 'RectangleCovers.Three.mem_S_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Three.mem_S_paper

/-- info: 'RectangleCovers.closeToThreeHalves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closeToThreeHalves

end RectangleCovers
