module

public import RectangleCovers.Runs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring

/-! # The order of the sides and events of `P'`, and its active rectangles

For any two sides of `P'` that the proof compares, a lemma says which one comes first, in terms of the
numbers of `P`. Two further lemmas for base states and two for inserted states say which rectangles of `P'`
are active. After that, the proofs about runs of `P'` are case distinctions with inequalities. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Plan
variable {P : Plan}

/-! ## Triples

The numbers `pos u v w` are ordered like the triples `(u, v, w)`: the first entry counts most. -/

/-- If `w` and `w'` lie in `[0, L)`, then the numbers `A * L + w` are ordered like the pairs `(A, w)`. -/
theorem pair_lt {L A w A' w' : ℤ} (hw : 0 ≤ w ∧ w < L) (hw' : 0 ≤ w' ∧ w' < L) :
    A * L + w < A' * L + w' ↔ A < A' ∨ (A = A' ∧ w < w') := by
  have hL : 0 ≤ L := by omega
  rcases lt_trichotomy A A' with h | h | h
  · have h1 : (A + 1) * L ≤ A' * L := mul_le_mul_of_nonneg_right (by omega) hL
    have h2 : (A + 1) * L = A * L + L := by ring
    constructor
    · intro _
      exact Or.inl h
    · intro _
      linarith [hw.2, hw'.1]
  · subst h
    constructor
    · intro h1
      exact Or.inr ⟨rfl, by linarith⟩
    · rintro (h1 | ⟨_, h1⟩)
      · exact absurd h1 (lt_irrefl _)
      · linarith
  · have h1 : (A' + 1) * L ≤ A * L := mul_le_mul_of_nonneg_right (by omega) hL
    have h2 : (A' + 1) * L = A' * L + L := by ring
    constructor
    · intro h3
      exfalso
      linarith [hw.1, hw'.2]
    · rintro (h3 | ⟨h3, _⟩)
      · exact absurd h3 (not_lt_of_gt h)
      · exact absurd h3 (ne_of_gt h)

theorem pair_eq {L A w A' w' : ℤ} (hw : 0 ≤ w ∧ w < L) (hw' : 0 ≤ w' ∧ w' < L) :
    A * L + w = A' * L + w' ↔ A = A' ∧ w = w' := by
  constructor
  · intro h
    have h1 : ¬ (A < A' ∨ (A = A' ∧ w < w')) := fun h3 => ne_of_lt ((pair_lt hw hw').2 h3) h
    have h2 : ¬ (A' < A ∨ (A' = A ∧ w' < w)) := fun h3 => ne_of_lt ((pair_lt hw' hw).2 h3) h.symm
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pos_lt {u v w u' v' w' : ℤ} (hv : 0 ≤ v ∧ v < P.L) (hw : 0 ≤ w ∧ w < P.L) (hv' : 0 ≤ v' ∧ v' < P.L)
    (hw' : 0 ≤ w' ∧ w' < P.L) :
    P.pos u v w < P.pos u' v' w' ↔ u < u' ∨ (u = u' ∧ (v < v' ∨ (v = v' ∧ w < w'))) := by
  show (u * P.L + v) * P.L + w < (u' * P.L + v') * P.L + w' ↔ _
  rw [pair_lt hw hw', pair_lt hv hv', pair_eq hv hv']
  omega

theorem pos_inj {u v w u' v' w' : ℤ} (hv : 0 ≤ v ∧ v < P.L) (hw : 0 ≤ w ∧ w < P.L) (hv' : 0 ≤ v' ∧ v' < P.L)
    (hw' : 0 ≤ w' ∧ w' < P.L) : P.pos u v w = P.pos u' v' w' ↔ u = u' ∧ v = v' ∧ w = w' := by
  show (u * P.L + v) * P.L + w = (u' * P.L + v') * P.L + w' ↔ _
  rw [pair_eq hw hw', pair_eq hv hv', and_assoc]

/-- A triple with entries in `[0, L)` gives a number in `[0, L ^ 3)`. -/
theorem pos_mem {u v w : ℤ} (hu : 0 ≤ u ∧ u < P.L) (hv : 0 ≤ v ∧ v < P.L) (hw : 0 ≤ w ∧ w < P.L) :
    0 ≤ P.pos u v w ∧ P.pos u v w < P.L ^ 3 := by
  have hL : 0 ≤ P.L := by omega
  have h0 : (0 : ℤ) ≤ 0 ∧ 0 < P.L := by omega
  constructor
  · show 0 ≤ (u * P.L + v) * P.L + w
    have h1 : 0 ≤ u * P.L := mul_nonneg hu.1 hL
    have h2 : 0 ≤ (u * P.L + v) * P.L := mul_nonneg (by linarith [hv.1]) hL
    linarith [hw.1]
  · show (u * P.L + v) * P.L + w < P.L ^ 3
    have h1 : P.L ^ 3 = (P.L * P.L + 0) * P.L + 0 := by ring
    rw [h1, pair_lt hw h0, pair_lt hv h0]
    exact Or.inl (Or.inl hu.2)

/-! ## Windows

The window of an open rectangle `o` is `[p_o, q_o]`, both ends included. -/

/-- Either `y` lies in a window and `base y` is the left end of a window that contains `y`, or `y` lies in no
window and `base y = y`. -/
theorem base_cases (y : ℤ) :
    (∃ o, P.p o ≤ y ∧ y ≤ P.q o ∧ P.base y = P.p o) ∨ ((∀ o, y < P.p o ∨ P.q o < y) ∧ P.base y = y) := by
  classical
  by_cases h : ∃ o, P.p o ≤ y ∧ y ≤ P.q o
  · have h1 : P.base y = P.p h.choose := dite_eq_left h
    exact Or.inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2, h1⟩
  · have h1 : P.base y = y := dite_eq_right h
    refine Or.inr ⟨fun o => ?_, h1⟩
    by_contra h2
    exact h ⟨o, by omega, by omega⟩

/-- The places of `y` and `base y`, seen from the window of `o`: both before it, or `y` in it and `base y` its left
end, or both after it. -/
theorem base_rel (hP : P.Good) (o : P.O) (y : ℤ) :
    (y < P.p o ∧ P.base y < P.p o) ∨ (P.p o ≤ y ∧ y ≤ P.q o ∧ P.base y = P.p o) ∨ (P.q o < y ∧ P.q o < P.base y) := by
  rcases base_cases (P := P) y with ⟨o', h1, h2, h3⟩ | ⟨h1, h2⟩
  · rcases eq_or_ne o' o with e | e
    · subst e
      exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · have h4 := hP.h1 o' o e
      have h5 := hP.pq o'
      have h6 := hP.pq o
      omega
  · have h3 := h1 o
    omega

theorem base_in (hP : P.Good) {o : P.O} {y : ℤ} (h1 : P.p o ≤ y) (h2 : y ≤ P.q o) : P.base y = P.p o := by
  have h3 := base_rel hP o y
  omega

theorem base_out {y : ℤ} (h : ∀ o, y < P.p o ∨ P.q o < y) : P.base y = y := by
  rcases base_cases (P := P) y with ⟨o, h1, h2, _⟩ | ⟨_, h2⟩
  · have h3 := h o
    omega
  · exact h2

theorem off_cases (y : ℤ) :
    (P.base y = y ∧ P.off y = 0) ∨ (P.base y ≠ y ∧ P.off y = y - P.base y + 1) := by
  by_cases h : P.base y = y
  · have h1 : P.off y = 0 := ite_eq_left h
    exact Or.inl ⟨h, h1⟩
  · have h1 : P.off y = y - P.base y + 1 := ite_eq_right h
    exact Or.inr ⟨h, h1⟩

/-- For a side `y` of `P`, the numbers `base y` and `off y` are small enough for a triple, and `off y` is not 1. -/
theorem base_mem (hP : P.Good) {y : ℤ} (hy : 0 ≤ y ∧ y < P.M) :
    (0 ≤ P.base y ∧ P.base y ≤ y) ∧ 0 ≤ P.off y ∧ P.off y < P.L ∧ P.off y ≠ 1 := by
  have hL : P.L = P.M + 2 := rfl
  have h0 : 0 ≤ P.base y ∧ P.base y ≤ y := by
    rcases base_cases (P := P) y with ⟨o, h1, h2, h3⟩ | ⟨_, h2⟩
    · have h4 := hP.p_mem o
      omega
    · omega
  have h5 := off_cases (P := P) y
  omega

/-- A side or an event of `P` may stand at every place of a triple. -/
theorem lt_L {x : ℤ} (hx : 0 ≤ x ∧ x < P.M) : 0 ≤ x ∧ x < P.L := by
  have hL : P.L = P.M + 2 := rfl
  omega

theorem one_lt_L {x : ℤ} (hx : 0 ≤ x ∧ x < P.M) : (0 : ℤ) ≤ 1 ∧ 1 < P.L := by
  have hL : P.L = P.M + 2 := rfl
  omega

theorem zero_lt_L {x : ℤ} (hx : 0 ≤ x ∧ x < P.M) : (0 : ℤ) ≤ 0 ∧ 0 < P.L := by
  have hL : P.L = P.M + 2 := rfl
  omega

theorem off_mem (hP : P.Good) {y : ℤ} (hy : 0 ≤ y ∧ y < P.M) : 0 ≤ P.off y ∧ P.off y < P.L :=
  ⟨(base_mem hP hy).2.1, (base_mem hP hy).2.2.1⟩

/-! ## Sides, from left to right -/

/-- A base copy keeps the order of the sides. -/
theorem xB_lt_same (hP : P.Good) {o : P.O} {x x' : ℤ} (hx : 0 ≤ x ∧ x < P.M) (hx' : 0 ≤ x' ∧ x' < P.M) :
    P.xB o x < P.xB o x' ↔ x < x' := by
  have h := pos_lt (P := P) (u := P.p o) (u' := P.p o) (lt_L hx) (one_lt_L hx) (lt_L hx') (one_lt_L hx)
  show P.pos (P.p o) x 1 < P.pos (P.p o) x' 1 ↔ _
  rw [h]
  omega

/-- The base copies stand side by side, in the order of the open rectangles. -/
theorem xB_lt_of_p (hP : P.Good) {o o' : P.O} (h : P.p o < P.p o') {x x' : ℤ} (hx : 0 ≤ x ∧ x < P.M)
    (hx' : 0 ≤ x' ∧ x' < P.M) : P.xB o x < P.xB o' x' :=
  (pos_lt (P := P) (lt_L hx) (one_lt_L hx) (lt_L hx') (one_lt_L hx)).2 (Or.inl h)

/-- An inserted copy keeps the order of the sides. -/
theorem xC_lt_xC (hP : P.Good) {t : P.N} {y y' : ℤ} (hy : 0 ≤ y ∧ y < P.M) (hy' : 0 ≤ y' ∧ y' < P.M) :
    P.xC t y < P.xC t y' ↔ y < y' := by
  have hr := lt_L (hP.rho_mem t)
  have h := pos_lt (P := P) (u := P.base y) (u' := P.base y') hr (off_mem hP hy) hr (off_mem hP hy')
  show P.pos (P.base y) (P.rho t) (P.off y) < P.pos (P.base y') (P.rho t) (P.off y') ↔ _
  rw [h]
  have e1 := off_cases (P := P) y
  have e2 := off_cases (P := P) y'
  rcases base_cases (P := P) y with ⟨o, h1, h2, h3⟩ | ⟨_, h2⟩
  · have h4 := base_rel hP o y'
    have h5 := hP.pq o
    omega
  · rcases base_cases (P := P) y' with ⟨o, h1, h4, h3⟩ | ⟨_, h4⟩
    · have h5 := base_rel hP o y
      have h6 := hP.pq o
      omega
    · omega

/-- The side `B_o x` comes before `C_t y` if and only if `y` lies after the window of `o`, or `y = p_o` and
`x < ρ_t`, or `y` is another place of the window and `x ≤ ρ_t`. -/
theorem xB_lt_xC (hP : P.Good) {o : P.O} {t : P.N} {x y : ℤ} (hx : 0 ≤ x ∧ x < P.M) (hy : 0 ≤ y ∧ y < P.M) :
    P.xB o x < P.xC t y ↔
      P.q o < y ∨ (y = P.p o ∧ x < P.rho t) ∨ (P.p o < y ∧ y ≤ P.q o ∧ x ≤ P.rho t) := by
  have h := pos_lt (P := P) (u := P.p o) (u' := P.base y) (lt_L hx) (one_lt_L hx) (lt_L (hP.rho_mem t)) (off_mem hP hy)
  show P.pos (P.p o) x 1 < P.pos (P.base y) (P.rho t) (P.off y) ↔ _
  rw [h]
  have e1 := off_cases (P := P) y
  have e2 := base_rel hP o y
  have e3 := hP.pq o
  omega

/-- The side `C_t y` comes before `B_o x` if and only if `y` lies before the window of `o`, or `y = p_o` and
`ρ_t ≤ x`, or `y` is another place of the window and `ρ_t < x`. -/
theorem xC_lt_xB (hP : P.Good) {o : P.O} {t : P.N} {x y : ℤ} (hx : 0 ≤ x ∧ x < P.M) (hy : 0 ≤ y ∧ y < P.M) :
    P.xC t y < P.xB o x ↔
      y < P.p o ∨ (y = P.p o ∧ P.rho t ≤ x) ∨ (P.p o < y ∧ y ≤ P.q o ∧ P.rho t < x) := by
  have h := pos_lt (P := P) (u := P.base y) (u' := P.p o) (lt_L (hP.rho_mem t)) (off_mem hP hy) (lt_L hx) (one_lt_L hx)
  show P.pos (P.base y) (P.rho t) (P.off y) < P.pos (P.p o) x 1 ↔ _
  rw [h]
  have e1 := off_cases (P := P) y
  have e2 := base_rel hP o y
  have e3 := hP.pq o
  omega

/-- For different inserted copies `C_t` and `C_u`, and for `z` in the window of `o`: `C_t y` comes before `C_u z`
if and only if `y` lies before this window, or `y` lies in it and `ρ_t < ρ_u`. -/
theorem xC_lt_window (hP : P.Good) {o : P.O} {t u : P.N} (htu : t ≠ u) {y z : ℤ} (hy : 0 ≤ y ∧ y < P.M)
    (h1 : P.p o ≤ z) (h2 : z ≤ P.q o) :
    P.xC t y < P.xC u z ↔ y < P.p o ∨ (P.p o ≤ y ∧ y ≤ P.q o ∧ P.rho t < P.rho u) := by
  have hp := hP.p_mem o
  have hq := hP.q_mem o
  have hz : 0 ≤ z ∧ z < P.M := by omega
  have h := pos_lt (P := P) (u := P.base y) (u' := P.base z) (lt_L (hP.rho_mem t)) (off_mem hP hy)
    (lt_L (hP.rho_mem u)) (off_mem hP hz)
  show P.pos (P.base y) (P.rho t) (P.off y) < P.pos (P.base z) (P.rho u) (P.off z) ↔ _
  rw [h, base_in hP h1 h2]
  have e2 := base_rel hP o y
  have e3 := hP.pq o
  have e4 : P.rho t ≠ P.rho u := fun e => htu (hP.rho_inj t u e)
  omega

/-- The same in the other direction: `C_u z` comes before `C_t y` if and only if `y` lies after the window, or `y`
lies in it and `ρ_u < ρ_t`. -/
theorem window_lt_xC (hP : P.Good) {o : P.O} {t u : P.N} (htu : t ≠ u) {y z : ℤ} (hy : 0 ≤ y ∧ y < P.M)
    (h1 : P.p o ≤ z) (h2 : z ≤ P.q o) :
    P.xC u z < P.xC t y ↔ P.q o < y ∨ (P.p o ≤ y ∧ y ≤ P.q o ∧ P.rho u < P.rho t) := by
  have hp := hP.p_mem o
  have hq := hP.q_mem o
  have hz : 0 ≤ z ∧ z < P.M := by omega
  have h := pos_lt (P := P) (u := P.base z) (u' := P.base y) (lt_L (hP.rho_mem u)) (off_mem hP hz)
    (lt_L (hP.rho_mem t)) (off_mem hP hy)
  show P.pos (P.base z) (P.rho u) (P.off z) < P.pos (P.base y) (P.rho t) (P.off y) ↔ _
  rw [h, base_in hP h1 h2]
  have e2 := base_rel hP o y
  have e3 := hP.pq o
  have e4 : P.rho t ≠ P.rho u := fun e => htu (hP.rho_inj t u e)
  omega

/-- Different open rectangles have different left sides. -/
theorem p_inj (hP : P.Good) {o o' : P.O} (h : P.p o = P.p o') : o = o' := by
  by_contra e
  have h1 := hP.h1 o o' e
  have h2 := hP.pq o
  have h3 := hP.pq o'
  omega

/-- A side of a base copy determines the copy and the side of `P`. -/
theorem xB_inj (hP : P.Good) {o o' : P.O} {x x' : ℤ} (hx : 0 ≤ x ∧ x < P.M) (hx' : 0 ≤ x' ∧ x' < P.M) :
    P.xB o x = P.xB o' x' ↔ o = o' ∧ x = x' := by
  constructor
  · intro h
    have h1 := (pos_inj (P := P) (lt_L hx) (one_lt_L hx) (lt_L hx') (one_lt_L hx)).1 h
    exact ⟨p_inj hP h1.1, h1.2.1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A side of an inserted copy determines the copy and the side of `P`. -/
theorem xC_inj (hP : P.Good) {t u : P.N} {y z : ℤ} (hy : 0 ≤ y ∧ y < P.M) (hz : 0 ≤ z ∧ z < P.M) :
    P.xC t y = P.xC u z ↔ t = u ∧ y = z := by
  constructor
  · intro h
    have h1 := (pos_inj (P := P) (lt_L (hP.rho_mem t)) (off_mem hP hy) (lt_L (hP.rho_mem u)) (off_mem hP hz)).1 h
    have h2 := base_mem hP hy
    have h3 := base_mem hP hz
    have e1 := off_cases (P := P) y
    have e2 := off_cases (P := P) z
    exact ⟨hP.rho_inj t u h1.2.1, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- No side of a base copy is a side of an inserted copy. -/
theorem xB_ne_xC (hP : P.Good) {o : P.O} {t : P.N} {x y : ℤ} (hx : 0 ≤ x ∧ x < P.M) (hy : 0 ≤ y ∧ y < P.M) :
    P.xB o x ≠ P.xC t y := by
  intro h
  have h1 := (pos_inj (P := P) (lt_L hx) (one_lt_L hx) (lt_L (hP.rho_mem t)) (off_mem hP hy)).1 h
  exact (base_mem hP hy).2.2.2 h1.2.2.symm

/-! ## Active rectangles (Section 4.1)

`P.tB o σ` is a base state: the event `σ` has just happened in `B_o`. `P.tC t σ` is the inserted state `(t, σ)`. -/

/-- In the base state `P.tB o σ`, the base copy `B_o` is in state `σ` of `P`. -/
theorem act_tB_bI (hP : P.Good) {o : P.O} {σ : ℤ} (hσ : 0 ≤ σ ∧ σ < P.M) (i : P.I) :
    P.step.Act (P.tB o σ) (P.bI o i) ↔ P.Act σ i := by
  show P.pos (P.s i) 0 (P.p o) ≤ P.pos σ 0 (P.p o) ∧ P.pos σ 0 (P.p o) < P.pos (P.e i) 0 (P.p o) ↔ P.s i ≤ σ ∧ σ < P.e i
  have h0 := zero_lt_L (P := P) hσ
  have hp := lt_L (hP.p_mem o)
  have e1 := pos_lt (P := P) (u := σ) (u' := P.s i) h0 hp h0 hp
  have e2 := pos_lt (P := P) (u := σ) (u' := P.e i) h0 hp h0 hp
  omega

/-- In the base state `P.tB o σ`, the inserted copy `C_u` has only its stubs active, and these only if `τ_u < σ`,
that is, if `C_u` has already run. -/
theorem act_tB_cI (hP : P.Good) {o : P.O} {σ : ℤ} (hσ : 0 ≤ σ ∧ σ < P.M) (u : P.N) (i : P.I) :
    P.step.Act (P.tB o σ) (P.cI u i) ↔ P.tau u < σ ∧ ∃ o', i = P.opn o' := by
  have h0 := zero_lt_L (P := P) hσ
  have h1 := one_lt_L (P := P) hσ
  have hp := lt_L (hP.p_mem o)
  have e1 := pos_lt (P := P) (u := σ) (u' := P.tau u) h0 hp h1 (lt_L (hP.s_mem i))
  by_cases h : ∃ o', i = P.opn o'
  · have h2 : P.step.Act (P.tB o σ) (P.cI u i) ↔
        P.pos (P.tau u) 1 (P.s i) ≤ P.pos σ 0 (P.p o) ∧ P.pos σ 0 (P.p o) < P.step.e (P.cI u i) := Iff.rfl
    obtain ⟨o', rfl⟩ := h
    rw [h2, e_stub]
    have e2 := pos_lt (P := P) (u := σ) (u' := P.M) h0 hp (lt_L (hP.rho_mem u)) (lt_L (hP.p_mem o'))
    have h3 : P.tZ u (P.p o') = P.pos P.M (P.rho u) (P.p o') := rfl
    rw [h3]
    constructor
    · intro h4
      exact ⟨by omega, o', rfl⟩
    · intro h4
      have h5 := h4.1
      omega
  · have h2 : P.step.Act (P.tB o σ) (P.cI u i) ↔
        P.pos (P.tau u) 1 (P.s i) ≤ P.pos σ 0 (P.p o) ∧ P.pos σ 0 (P.p o) < P.step.e (P.cI u i) := Iff.rfl
    rw [h2, e_cI P u i fun o' ho => h ⟨o', ho.symm⟩]
    have e2 := pos_lt (P := P) (u := σ) (u' := P.tau u) h0 hp h1 (lt_L (hP.e_mem i))
    have h3 : P.tC u (P.e i) = P.pos (P.tau u) 1 (P.e i) := rfl
    rw [h3]
    constructor
    · intro h4
      exfalso
      omega
    · intro h4
      exact absurd h4.2 h

theorem Good.E_lt (hP : P.Good) : P.E < P.M :=
  hP.neO.elim fun o => (hP.h2o o).trans (hP.eM _)

/-- In the inserted state `(t, σ)`, every base copy is in state `τ_t` of `P`. -/
theorem act_tC_bI (hP : P.Good) {t : P.N} {σ : ℤ} (hσ : 0 ≤ σ ∧ σ ≤ P.E) (o : P.O) (i : P.I) :
    P.step.Act (P.tC t σ) (P.bI o i) ↔ P.Act (P.tau t) i := by
  show P.pos (P.s i) 0 (P.p o) ≤ P.pos (P.tau t) 1 σ ∧ P.pos (P.tau t) 1 σ < P.pos (P.e i) 0 (P.p o) ↔
    P.s i ≤ P.tau t ∧ P.tau t < P.e i
  have hσ' : 0 ≤ σ ∧ σ < P.M := ⟨hσ.1, hσ.2.trans_lt hP.E_lt⟩
  have h0 := zero_lt_L (P := P) hσ'
  have h1 := one_lt_L (P := P) hσ'
  have hp := lt_L (hP.p_mem o)
  have e1 := pos_lt (P := P) (u := P.tau t) (u' := P.s i) h1 (lt_L hσ') h0 hp
  have e2 := pos_lt (P := P) (u := P.tau t) (u' := P.e i) h1 (lt_L hσ') h0 hp
  omega

/-- In the inserted state `(t, σ)`, the copy `C_t` is in state `σ` of `P`. Of the other inserted copies only
stubs are active, and only those of nodes that start before `t`. -/
theorem act_tC_cI (hP : P.Good) {t : P.N} {σ : ℤ} (hσ : 0 ≤ σ ∧ σ ≤ P.E) (u : P.N) (i : P.I) :
    P.step.Act (P.tC t σ) (P.cI u i) ↔ (u = t ∧ P.Act σ i) ∨ (P.tau u < P.tau t ∧ ∃ o', i = P.opn o') := by
  have hσ' : 0 ≤ σ ∧ σ < P.M := ⟨hσ.1, hσ.2.trans_lt hP.E_lt⟩
  have h1 := one_lt_L (P := P) hσ'
  have ht := hP.tau_mem t
  have e1 := pos_lt (P := P) (u := P.tau t) (u' := P.tau u) h1 (lt_L hσ') h1 (lt_L (hP.s_mem i))
  have h2 : P.step.Act (P.tC t σ) (P.cI u i) ↔
      P.pos (P.tau u) 1 (P.s i) ≤ P.pos (P.tau t) 1 σ ∧ P.pos (P.tau t) 1 σ < P.step.e (P.cI u i) := Iff.rfl
  have h6 : P.Act σ i ↔ P.s i ≤ σ ∧ σ < P.e i := Iff.rfl
  by_cases h : ∃ o', i = P.opn o'
  · obtain ⟨o', rfl⟩ := h
    rw [h2, e_stub, h6]
    have e2 := pos_lt (P := P) (u := P.tau t) (u' := P.M) h1 (lt_L hσ') (lt_L (hP.rho_mem u)) (lt_L (hP.p_mem o'))
    have h3 : P.tZ u (P.p o') = P.pos P.M (P.rho u) (P.p o') := rfl
    have h7 := hP.h2o o'
    rw [h3]
    constructor
    · intro h4
      rcases lt_or_ge (P.tau u) (P.tau t) with h5 | h5
      · exact Or.inr ⟨h5, o', rfl⟩
      · have h8 : P.tau u = P.tau t := by omega
        exact Or.inl ⟨hP.tau_inj u t h8, by omega, by omega⟩
    · rintro (⟨h4, h5⟩ | ⟨h4, _⟩)
      · subst h4
        omega
      · omega
  · rw [h2, e_cI P u i fun o' ho => h ⟨o', ho.symm⟩, h6]
    have e2 := pos_lt (P := P) (u := P.tau t) (u' := P.tau u) h1 (lt_L hσ') h1 (lt_L (hP.e_mem i))
    have h3 : P.tC u (P.e i) = P.pos (P.tau u) 1 (P.e i) := rfl
    rw [h3]
    constructor
    · intro h4
      have h8 : P.tau u = P.tau t := by omega
      exact Or.inl ⟨hP.tau_inj u t h8, by omega, by omega⟩
    · rintro (⟨h4, h5⟩ | ⟨_, h5⟩)
      · subst h4
        omega
      · exact absurd h5 h

end RectangleCovers.Plan
