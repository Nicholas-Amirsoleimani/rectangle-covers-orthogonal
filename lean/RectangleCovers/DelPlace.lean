module

public import RectangleCovers.DelPlan
public import RectangleCovers.Place

/-! # The order of the sides of `P'`

First the region of a plan, row by row. Then the words of four digits that stand for the sides of `P'`: how they
are ordered, and the digits of the sides and columns of an inserted copy. Later files use mainly two results: the
column `φ_K(z)` lies where it should (`xK_le_phi`), and a side of `P'` determines the copy and the side of `P`
(`xK_inj`). -/

@[expose] public section

noncomputable section

namespace RectangleCovers.TPlan
variable {P : TPlan} {S : Nodes}

/-! ## The region of a plan, row by row -/

/-- The cells in row `y` of the region are the columns of the rectangles that are active in state `y`. -/
theorem mem_region {x y : ℤ} : (x, y) ∈ P.region ↔ ∃ i, (P.l i ≤ x ∧ x < P.r i) ∧ P.Act y i := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
    exact ⟨i, mem_box.1 hi⟩
  · rintro ⟨i, hi⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, mem_box.2 hi⟩

/-- The left end of a run is the left side of an active rectangle. -/
theorem run_left {σ a b : ℤ} (h : RowRun P.region σ a b) : ∃ i, P.Act σ i ∧ P.l i = a := by
  obtain ⟨i, hi, h1⟩ := mem_region.1 (h.mem a le_rfl h.lt)
  refine ⟨i, h1, ?_⟩
  by_contra h2
  exact h.left (mem_region.2 ⟨i, by omega, h1⟩)

/-- The right end of a run is the right side of an active rectangle. -/
theorem run_right {σ a b : ℤ} (h : RowRun P.region σ a b) : ∃ i, P.Act σ i ∧ P.r i = b := by
  have h0 := h.lt
  obtain ⟨i, hi, h1⟩ := mem_region.1 (h.mem (b - 1) (by omega) (by omega))
  refine ⟨i, h1, ?_⟩
  by_contra h2
  exact h.right (mem_region.2 ⟨i, by omega, h1⟩)

/-- No active rectangle begins to the left of a run and reaches its left end `a`. -/
theorem run_not_left (hP : P.Good) {σ a b : ℤ} (h : RowRun P.region σ a b) {i : P.I} (hi : P.Act σ i) :
    ¬ (P.l i < a ∧ a ≤ P.r i) := by
  intro h1
  obtain ⟨j, _, e⟩ := run_left h
  have h2 := hP.sides j i
  exact h.left (mem_region.2 ⟨i, by omega, hi⟩)

/-- No active rectangle contains the column `b` directly to the right of a run. -/
theorem run_not_right (hP : P.Good) {σ a b : ℤ} (h : RowRun P.region σ a b) {i : P.I} (hi : P.Act σ i) :
    ¬ (P.l i ≤ b ∧ b < P.r i) := fun h1 => h.right (mem_region.2 ⟨i, h1, hi⟩)

theorem Good.pqE (hP : P.Good) (o : P.O) : P.pE o < P.qE o := hP.lr _
theorem Good.pqL (hP : P.Good) (o : P.O) : P.pL o < P.qL o := hP.lr _
theorem Good.l_mem (hP : P.Good) (i : P.I) : -P.M < P.l i ∧ P.l i < P.M := ⟨hP.Ml i, (hP.lr i).trans (hP.rM i)⟩
theorem Good.r_mem (hP : P.Good) (i : P.I) : -P.M < P.r i ∧ P.r i < P.M := ⟨(hP.Ml i).trans (hP.lr i), hP.rM i⟩
theorem Good.pE_mem (hP : P.Good) (o : P.O) : -P.M < P.pE o ∧ P.pE o < P.M := hP.l_mem _
theorem Good.qE_mem (hP : P.Good) (o : P.O) : -P.M < P.qE o ∧ P.qE o < P.M := hP.r_mem _
theorem Good.pL_mem (hP : P.Good) (o : P.O) : -P.M < P.pL o ∧ P.pL o < P.M := hP.l_mem _
theorem Good.qL_mem (hP : P.Good) (o : P.O) : -P.M < P.qL o ∧ P.qL o < P.M := hP.r_mem _

theorem Good.M_pos (hP : P.Good) : 0 < P.M := by
  obtain ⟨o⟩ := hP.neO
  have h1 := hP.pE_mem o
  omega

/-- Different early rectangles have different left sides. -/
theorem pE_inj (hP : P.Good) {o o' : P.O} (h : P.pE o = P.pE o') : o = o' := by
  by_contra e
  have h1 := hP.wee o o' e
  have h2 := hP.pqE o
  have h3 := hP.pqE o'
  omega

/-- Different late rectangles have different left sides. -/
theorem pL_inj (hP : P.Good) {o o' : P.O} (h : P.pL o = P.pL o') : o = o' := by
  by_contra e
  have h1 := hP.wll o o' e
  have h2 := hP.pqL o
  have h3 := hP.pqL o'
  omega

/-- `c_t` is the left side of a rectangle that is active in state `τ_t`. -/
theorem NodesGood.c_side (hS : P.NodesGood S) (t : S.N) : ∃ i, P.Act (S.tau t) i ∧ P.l i = S.c t :=
  run_left (hS.priv t).run
/-- `ρ_t` is the right side of a rectangle that is active in state `τ_t`. -/
theorem NodesGood.rho_side (hS : P.NodesGood S) (t : S.N) : ∃ i, P.Act (S.tau t) i ∧ P.r i = S.rho t :=
  run_right (hS.priv t).run

theorem c_mem (hP : P.Good) (hS : P.NodesGood S) (t : S.N) : -P.M < S.c t ∧ S.c t < P.M := by
  obtain ⟨i, _, e⟩ := hS.c_side t
  rw [← e]; exact hP.l_mem i
theorem rho_mem (hP : P.Good) (hS : P.NodesGood S) (t : S.N) : -P.M < S.rho t ∧ S.rho t < P.M := by
  obtain ⟨i, _, e⟩ := hS.rho_side t
  rw [← e]; exact hP.r_mem i
/-- The left side of a node is not the right side of a node. -/
theorem c_ne_rho (hP : P.Good) (hS : P.NodesGood S) (t t' : S.N) : S.c t ≠ S.rho t' := by
  obtain ⟨i, _, e⟩ := hS.c_side t
  obtain ⟨j, _, e'⟩ := hS.rho_side t'
  rw [← e, ← e']; exact hP.sides i j
/-- The state `τ_t` lies in `[0, T)`. -/
theorem tau_mem (hP : P.Good) (hS : P.NodesGood S) (t : S.N) : 0 ≤ S.tau t ∧ S.tau t < P.T := by
  obtain ⟨i, h, _⟩ := hS.c_side t
  have h1 : P.s i ≤ S.tau t ∧ S.tau t < P.e i := h
  have h2 := hP.s0 i
  have h3 := hP.eT i
  omega

/-! ## Words of four digits -/

/-- `x` may stand as a digit: it lies strictly between `-H` and `H`. -/
def Dig (P : TPlan) (x : ℤ) : Prop := -P.H < x ∧ x < P.H

theorem dig {x : ℤ} (h : -(2 * P.M + 1) ≤ x ∧ x ≤ 2 * P.M + 1) : P.Dig x := by
  have hH : P.H = 2 * P.M + 2 := rfl
  show -P.H < x ∧ x < P.H
  omega

/-- If `w` and `w'` are digits, then the numbers `A * L + w` are ordered like the pairs `(A, w)`. -/
theorem spair_lt {A w A' w' : ℤ} (hw : P.Dig w) (hw' : P.Dig w') :
    A * P.L + w < A' * P.L + w' ↔ A < A' ∨ (A = A' ∧ w < w') := by
  have hL : P.L = 2 * P.H := rfl
  have h1 : -P.H < w ∧ w < P.H := hw
  have h2 : -P.H < w' ∧ w' < P.H := hw'
  have h := Plan.pair_lt (L := P.L) (A := A) (w := w + P.H) (A' := A') (w' := w' + P.H) (by omega) (by omega)
  constructor
  · intro h3
    have h4 := h.1 (by linarith)
    omega
  · intro h3
    have h4 := h.2 (by omega)
    linarith

theorem spair_eq {A w A' w' : ℤ} (hw : P.Dig w) (hw' : P.Dig w') :
    A * P.L + w = A' * P.L + w' ↔ A = A' ∧ w = w' := by
  constructor
  · intro h
    have h1 : ¬ (A < A' ∨ (A = A' ∧ w < w')) := fun h3 => ne_of_lt ((spair_lt hw hw').2 h3) h
    have h2 : ¬ (A' < A ∨ (A' = A ∧ w' < w)) := fun h3 => ne_of_lt ((spair_lt hw' hw).2 h3) h.symm
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The integers `pos a b c w` are ordered like the words `(a, b, c, w)`: the first digit counts most. -/
theorem pos_lt {a b c w a' b' c' w' : ℤ} (hb : P.Dig b) (hc : P.Dig c) (hw : P.Dig w) (hb' : P.Dig b') (hc' : P.Dig c')
    (hw' : P.Dig w') : P.pos a b c w < P.pos a' b' c' w' ↔
      a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ (c < c' ∨ (c = c' ∧ w < w'))))) := by
  show ((a * P.L + b) * P.L + c) * P.L + w < ((a' * P.L + b') * P.L + c') * P.L + w' ↔ _
  rw [spair_lt hw hw', spair_lt hc hc', spair_lt hb hb', spair_eq hc hc', spair_eq hb hb']
  omega

/-- the same for `≤` -/
theorem pos_le {a b c w a' b' c' w' : ℤ} (hb : P.Dig b) (hc : P.Dig c) (hw : P.Dig w) (hb' : P.Dig b') (hc' : P.Dig c')
    (hw' : P.Dig w') : P.pos a b c w ≤ P.pos a' b' c' w' ↔
      a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ (c < c' ∨ (c = c' ∧ w ≤ w'))))) := by
  rw [← not_lt, pos_lt hb' hc' hw' hb hc hw]
  omega

/-- Different words give different integers. -/
theorem pos_inj {a b c w a' b' c' w' : ℤ} (hb : P.Dig b) (hc : P.Dig c) (hw : P.Dig w) (hb' : P.Dig b') (hc' : P.Dig c')
    (hw' : P.Dig w') : P.pos a b c w = P.pos a' b' c' w' ↔ a = a' ∧ b = b' ∧ c = c' ∧ w = w' := by
  show ((a * P.L + b) * P.L + c) * P.L + w = ((a' * P.L + b') * P.L + c') * P.L + w' ↔ _
  rw [spair_eq hw hw', spair_eq hc hc', spair_eq hb hb', and_assoc, and_assoc]

/-- A word of four digits lies strictly between `-L ^ 4` and `L ^ 4`. -/
theorem pos_mem (hP : P.Good) {a b c w : ℤ} (ha : P.Dig a) (hb : P.Dig b) (hc : P.Dig c) (hw : P.Dig w) :
    -P.L ^ 4 < P.pos a b c w ∧ P.pos a b c w < P.L ^ 4 := by
  have hM := hP.M_pos
  have h0 : P.Dig 0 := dig (by omega)
  have e1 : P.pos P.L 0 0 0 = P.L ^ 4 := by unfold pos; ring
  have e2 : P.pos (-P.L) 0 0 0 = -P.L ^ 4 := by unfold pos; ring
  have hL : P.L = 2 * P.H := rfl
  have h1 : -P.H < a ∧ a < P.H := ha
  rw [← e2, ← e1]
  exact ⟨(pos_lt h0 h0 h0 hb hc hw).2 (Or.inl (by omega)), (pos_lt hb hc hw h0 h0 h0).2 (Or.inl (by omega))⟩

theorem pos_sub_one (a b c w : ℤ) : P.pos a b c w - 1 = P.pos a b c (w - 1) := by unfold pos; ring

/-! ## Gaps and windows -/

/-- `gap q y` is the largest one of the numbers `q o` with `q o ≤ y`, or it is `-M`. -/
theorem gap_facts (q : P.O → ℤ) (y : ℤ) : (∀ o, q o ≤ y → q o ≤ P.gap q y) ∧
    (P.gap q y = -P.M ∨ ∃ o, P.gap q y = q o ∧ q o ≤ y) ∧ -P.M ≤ P.gap q y := by
  classical
  refine ⟨fun o ho => ?_, ?_, ?_⟩
  · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨o, Finset.mem_filter.2 ⟨Finset.mem_univ o, ho⟩, rfl⟩))
  · have h := Finset.max'_mem (insert (-P.M) ((Finset.univ.filter fun o => q o ≤ y).image q))
      (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.1 h with h | h
    · exact Or.inl h
    · obtain ⟨o, ho, e⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨o, e.symm, (Finset.mem_filter.1 ho).2⟩
  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem gap_le (q : P.O → ℤ) {y : ℤ} (hy : -P.M ≤ y) : P.gap q y ≤ y := by
  rcases (gap_facts q y).2.1 with h | ⟨o, h, ho⟩ <;> omega

theorem gap_mono (q : P.O → ℤ) {y z : ℤ} (h : y ≤ z) : P.gap q y ≤ P.gap q z := by
  rcases (gap_facts q y).2.1 with h1 | ⟨o, h1, ho⟩
  · rw [h1]; exact (gap_facts q z).2.2
  · rw [h1]; exact (gap_facts q z).1 o (ho.trans h)

/-- A gap between the late windows is not the left end of a late window. So words with this second digit lie in no
block. -/
theorem gapL_ne (hP : P.Good) (y : ℤ) (o : P.O) : P.gap P.qL y ≠ P.pL o := by
  intro e
  rcases (gap_facts P.qL y).2.1 with h1 | ⟨o', h1, _⟩
  · have h2 := hP.pL_mem o
    omega
  · exact hP.sides (P.lat o) (P.lat o') (e.symm.trans h1)

/-- A gap between the early windows is not the left end of an early window. -/
theorem gapE_ne (hP : P.Good) (y : ℤ) (o : P.O) : P.gap P.qE y ≠ P.pE o := by
  intro e
  rcases (gap_facts P.qE y).2.1 with h1 | ⟨o', h1, _⟩
  · have h2 := hP.pE_mem o
    omega
  · exact hP.sides (P.ear o) (P.ear o') (e.symm.trans h1)

/-- The two cases in the definition of `wdig`. -/
theorem wdig_cases (W : P.O → ℤ → Prop) (p q : P.O → ℤ) (w : P.O → ℤ → ℤ) (y : ℤ) :
    (∃ o, W o y ∧ P.wdig W p q w y = (p o, w o y)) ∨ ((∀ o, ¬ W o y) ∧ P.wdig W p q w y = (P.gap q y, y)) := by
  classical
  by_cases h : ∃ o, W o y
  · have h1 : P.wdig W p q w y = (p h.choose, w h.choose y) := dite_eq_left h
    exact Or.inl ⟨h.choose, h.choose_spec, h1⟩
  · have h1 : P.wdig W p q w y = (P.gap q y, y) := dite_eq_right h
    exact Or.inr ⟨fun o ho => h ⟨o, ho⟩, h1⟩

/-- The two digits of `sC y`: for `y` in the window of the late rectangle `o`, and for `y` in no late window. -/
theorem sC_cases (y : ℤ) :
    (∃ o, (P.pL o ≤ y ∧ y ≤ P.qL o) ∧ (P.sC y).1 = P.pL o ∧
      ((y = P.pL o ∧ (P.sC y).2 = -1) ∨ (y ≠ P.pL o ∧ (P.sC y).2 = y - P.pL o))) ∨
    ((∀ o, y < P.pL o ∨ P.qL o < y) ∧ (P.sC y).1 = P.gap P.qL y ∧ (P.sC y).2 = y) := by
  rcases P.wdig_cases (fun o y => P.pL o ≤ y ∧ y ≤ P.qL o) P.pL P.qL (fun o y => if y = P.pL o then -1 else y - P.pL o) y
    with ⟨o, h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : P.sC y = (P.pL o, if y = P.pL o then -1 else y - P.pL o) := h2
    refine Or.inl ⟨o, h1, by rw [h3], ?_⟩
    rw [h3]
    by_cases h4 : y = P.pL o
    · exact Or.inl ⟨h4, ite_eq_left h4⟩
    · exact Or.inr ⟨h4, ite_eq_right h4⟩
  · have h3 : P.sC y = (P.gap P.qL y, y) := h2
    refine Or.inr ⟨fun o => ?_, by rw [h3], by rw [h3]⟩
    have h4 : ¬ (P.pL o ≤ y ∧ y ≤ P.qL o) := h1 o
    omega

/-- The same for `cC y`. A window contains the column `pL o`, but not the column `qL o`. -/
theorem cC_cases (y : ℤ) :
    (∃ o, (P.pL o ≤ y ∧ y < P.qL o) ∧ (P.cC y).1 = P.pL o ∧ (P.cC y).2 = y - P.pL o) ∨
    ((∀ o, y < P.pL o ∨ P.qL o ≤ y) ∧ (P.cC y).1 = P.gap P.qL y ∧ (P.cC y).2 = y) := by
  rcases P.wdig_cases (fun o y => P.pL o ≤ y ∧ y < P.qL o) P.pL P.qL (fun o y => y - P.pL o) y
    with ⟨o, h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : P.cC y = (P.pL o, y - P.pL o) := h2
    exact Or.inl ⟨o, h1, by rw [h3], by rw [h3]⟩
  · have h3 : P.cC y = (P.gap P.qL y, y) := h2
    refine Or.inr ⟨fun o => ?_, by rw [h3], by rw [h3]⟩
    have h4 : ¬ (P.pL o ≤ y ∧ y < P.qL o) := h1 o
    omega

/-- The two digits of `sD y`: for `y` in the window of the early rectangle `o`, and for `y` in no early window. -/
theorem sD_cases (y : ℤ) :
    (∃ o, (P.pE o ≤ y ∧ y ≤ P.qE o) ∧ (P.sD y).1 = P.pE o ∧
      ((y = P.qE o ∧ (P.sD y).2 = 1) ∨ (y ≠ P.qE o ∧ (P.sD y).2 = y - P.qE o))) ∨
    ((∀ o, y < P.pE o ∨ P.qE o < y) ∧ (P.sD y).1 = P.gap P.qE y ∧ (P.sD y).2 = y) := by
  rcases P.wdig_cases (fun o y => P.pE o ≤ y ∧ y ≤ P.qE o) P.pE P.qE (fun o y => if y = P.qE o then 1 else y - P.qE o) y
    with ⟨o, h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : P.sD y = (P.pE o, if y = P.qE o then 1 else y - P.qE o) := h2
    refine Or.inl ⟨o, h1, by rw [h3], ?_⟩
    rw [h3]
    by_cases h4 : y = P.qE o
    · exact Or.inl ⟨h4, ite_eq_left h4⟩
    · exact Or.inr ⟨h4, ite_eq_right h4⟩
  · have h3 : P.sD y = (P.gap P.qE y, y) := h2
    refine Or.inr ⟨fun o => ?_, by rw [h3], by rw [h3]⟩
    have h4 : ¬ (P.pE o ≤ y ∧ y ≤ P.qE o) := h1 o
    omega

/-- the same for `cD y` -/
theorem cD_cases (y : ℤ) :
    (∃ o, (P.pE o ≤ y ∧ y < P.qE o) ∧ (P.cD y).1 = P.pE o ∧ (P.cD y).2 = y - P.qE o) ∨
    ((∀ o, y < P.pE o ∨ P.qE o ≤ y) ∧ (P.cD y).1 = P.gap P.qE y ∧ (P.cD y).2 = y) := by
  rcases P.wdig_cases (fun o y => P.pE o ≤ y ∧ y < P.qE o) P.pE P.qE (fun o y => y - P.qE o) y
    with ⟨o, h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : P.cD y = (P.pE o, y - P.qE o) := h2
    exact Or.inl ⟨o, h1, by rw [h3], by rw [h3]⟩
  · have h3 : P.cD y = (P.gap P.qE y, y) := h2
    refine Or.inr ⟨fun o => ?_, by rw [h3], by rw [h3]⟩
    have h4 : ¬ (P.pE o ≤ y ∧ y < P.qE o) := h1 o
    omega

/-! ## The digits are small enough -/

theorem sC_mem (hP : P.Good) {y : ℤ} (hy : -P.M ≤ y ∧ y ≤ P.M) :
    (-P.M ≤ (P.sC y).1 ∧ (P.sC y).1 ≤ P.M) ∧ (-(2 * P.M) ≤ (P.sC y).2 ∧ (P.sC y).2 ≤ 2 * P.M) := by
  have hM := hP.M_pos
  rcases sC_cases (P := P) y with ⟨o, h1, h2, h3⟩ | ⟨_, h2, h3⟩
  · have h4 := hP.pL_mem o
    omega
  · have h4 := gap_le P.qL hy.1
    have h5 := (gap_facts P.qL y).2.2
    omega

theorem cC_mem (hP : P.Good) {y : ℤ} (hy : -P.M ≤ y ∧ y ≤ P.M) :
    (-P.M ≤ (P.cC y).1 ∧ (P.cC y).1 ≤ P.M) ∧ (-(2 * P.M) ≤ (P.cC y).2 ∧ (P.cC y).2 ≤ 2 * P.M) := by
  have hM := hP.M_pos
  rcases cC_cases (P := P) y with ⟨o, h1, h2, h3⟩ | ⟨_, h2, h3⟩
  · have h4 := hP.pL_mem o
    omega
  · have h4 := gap_le P.qL hy.1
    have h5 := (gap_facts P.qL y).2.2
    omega

theorem sD_mem (hP : P.Good) {y : ℤ} (hy : -P.M ≤ y ∧ y ≤ P.M) :
    (-P.M ≤ (P.sD y).1 ∧ (P.sD y).1 ≤ P.M) ∧ (-(2 * P.M) ≤ (P.sD y).2 ∧ (P.sD y).2 ≤ 2 * P.M) := by
  have hM := hP.M_pos
  rcases sD_cases (P := P) y with ⟨o, h1, h2, h3⟩ | ⟨_, h2, h3⟩
  · have h4 := hP.pE_mem o
    have h5 := hP.qE_mem o
    omega
  · have h4 := gap_le P.qE hy.1
    have h5 := (gap_facts P.qE y).2.2
    omega

theorem cD_mem (hP : P.Good) {y : ℤ} (hy : -P.M ≤ y ∧ y ≤ P.M) :
    (-P.M ≤ (P.cD y).1 ∧ (P.cD y).1 ≤ P.M) ∧ (-(2 * P.M) ≤ (P.cD y).2 ∧ (P.cD y).2 ≤ 2 * P.M) := by
  have hM := hP.M_pos
  rcases cD_cases (P := P) y with ⟨o, h1, h2, h3⟩ | ⟨_, h2, h3⟩
  · have h4 := hP.pE_mem o
    have h5 := hP.qE_mem o
    omega
  · have h4 := gap_le P.qE hy.1
    have h5 := (gap_facts P.qE y).2.2
    omega

/-! ## Sides and columns of the copies -/

/-- In a copy `C_(t,i)`, the side `y` comes before the column `z` if and only if `y ≤ z`. (All sides and columns
of this copy have the same first and the same third digit.) -/
theorem sC_le_cC (hP : P.Good) {y z : ℤ} (hy : -P.M ≤ y) (hz : -P.M ≤ z) :
    ((P.sC y).1 < (P.cC z).1 ∨ ((P.sC y).1 = (P.cC z).1 ∧ (P.sC y).2 ≤ (P.cC z).2)) ↔ y ≤ z := by
  have g1 := gap_le P.qL hy
  have g2 := gap_le P.qL hz
  have g3 := gap_mono (P := P) P.qL (y := y) (z := z)
  have g4 := gap_mono (P := P) P.qL (y := z) (z := y)
  rcases sC_cases (P := P) y with ⟨o, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases cC_cases (P := P) z with ⟨o', k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · have a1 := hP.pqL o
    have a2 := hP.pqL o'
    rcases eq_or_ne o o' with e | e
    · subst e
      omega
    · have a3 := hP.wll o o' e
      omega
  · have a1 := hP.pqL o
    have a2 := (gap_facts P.qL z).1 o
    have a3 := k1 o
    omega
  · have a1 := hP.pqL o'
    have a2 := (gap_facts P.qL y).1 o'
    have a3 := h1 o'
    omega
  · omega

/-- The same in a copy `D_(t,j)`. -/
theorem sD_le_cD (hP : P.Good) {y z : ℤ} (hy : -P.M ≤ y) (hz : -P.M ≤ z) :
    ((P.sD y).1 < (P.cD z).1 ∨ ((P.sD y).1 = (P.cD z).1 ∧ (P.sD y).2 ≤ (P.cD z).2)) ↔ y ≤ z := by
  have g1 := gap_le P.qE hy
  have g2 := gap_le P.qE hz
  have g3 := gap_mono (P := P) P.qE (y := y) (z := z)
  have g4 := gap_mono (P := P) P.qE (y := z) (z := y)
  rcases sD_cases (P := P) y with ⟨o, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases cD_cases (P := P) z with ⟨o', k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · have a1 := hP.pqE o
    have a2 := hP.pqE o'
    rcases eq_or_ne o o' with e | e
    · subst e
      omega
    · have a3 := hP.wee o o' e
      omega
  · have a1 := hP.pqE o
    have a2 := (gap_facts P.qE z).1 o
    have a3 := k1 o
    omega
  · have a1 := hP.pqE o'
    have a2 := (gap_facts P.qE y).1 o'
    have a3 := h1 o'
    omega
  · omega

/-- A side of `P`, or a column between two of its sides, may stand as a digit. -/
theorem dM {x : ℤ} (hP : P.Good) (h : -P.M ≤ x ∧ x ≤ P.M) : P.Dig x := by
  have hM := hP.M_pos
  exact dig (by omega)
/-- Also twice as large numbers may stand as digits. -/
theorem dM2 {x : ℤ} (h : -(2 * P.M) ≤ x ∧ x ≤ 2 * P.M) : P.Dig x := dig (by omega)
theorem dl {x : ℤ} (hP : P.Good) (h : -P.M < x ∧ x < P.M) : P.Dig x := dM hP ⟨h.1.le, h.2.le⟩

/-- **The place of the column `φ_K(z)`.** It lies to the right of the side `K y` if and only if `y ≤ z`. So the
copy of a rectangle contains the column `φ_K(z)` if and only if the rectangle contains the column `z`. -/
theorem xK_le_phi (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {y z : ℤ} (hy : -P.M ≤ y ∧ y ≤ P.M)
    (hz : -P.M ≤ z ∧ z ≤ P.M) : P.xK S k y ≤ P.phi S k z ↔ y ≤ z := by
  have hM := hP.M_pos
  rcases k with ⟨i, j⟩ | ⟨t, i⟩ | ⟨t, j⟩
  · show P.pos (P.pE i) (P.pL j) y 0 ≤ P.pos (P.pE i) (P.pL j) z (2 * P.M + 1) ↔ _
    have d := dl hP (hP.pL_mem j)
    rw [pos_le d (dM hP hy) (dig (by omega)) d (dM hP hz) (dig (by omega))]
    omega
  · show P.pos (P.pE i) (P.sC y).1 (S.rho t) (P.sC y).2 ≤ P.pos (P.pE i) (P.cC z).1 (S.rho t) (P.cC z).2 ↔ _
    have d := dl hP (rho_mem hP hS t)
    have h1 := sC_mem hP hy
    have h2 := cC_mem hP hz
    rw [pos_le (dM hP h1.1) d (dM2 h1.2) (dM hP h2.1) d (dM2 h2.2), ← sC_le_cC hP hy.1 hz.1]
    omega
  · show P.pos (P.sD y).1 (P.pL j) (S.c t) (P.sD y).2 ≤ P.pos (P.cD z).1 (P.pL j) (S.c t) (P.cD z).2 ↔ _
    have d := dl hP (c_mem hP hS t)
    have d' := dl hP (hP.pL_mem j)
    have h1 := sD_mem hP hy
    have h2 := cD_mem hP hz
    rw [pos_le d' d (dM2 h1.2) d' d (dM2 h2.2), ← sD_le_cD hP hy.1 hz.1]
    omega

/-- the same with `<` -/
theorem phi_lt_xK (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {y z : ℤ} (hy : -P.M ≤ y ∧ y ≤ P.M)
    (hz : -P.M ≤ z ∧ z ≤ P.M) : P.phi S k z < P.xK S k y ↔ z < y := by
  rw [← not_le, xK_le_phi hP hS k hy hz, not_le]

/-- Every copy keeps the order of the sides. -/
theorem xK_lt (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {y z : ℤ} (hy : -P.M ≤ y ∧ y ≤ P.M)
    (hz : -P.M ≤ z ∧ z ≤ P.M) : P.xK S k y < P.xK S k z ↔ y < z := by
  rcases eq_or_ne y z with e | e
  · subst e
    omega
  have h1 := xK_le_phi hP hS k hy hy
  have h2 := phi_lt_xK hP hS k hz hy
  have h3 := xK_le_phi hP hS k hz hz
  have h4 := phi_lt_xK hP hS k hy hz
  omega

theorem xK_le (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {y z : ℤ} (hy : -P.M ≤ y ∧ y ≤ P.M)
    (hz : -P.M ≤ z ∧ z ≤ P.M) : P.xK S k y ≤ P.xK S k z ↔ y ≤ z := by
  rw [← not_lt, xK_lt hP hS k hz hy, not_lt]

/-- the bounds of a side of `P`, with `≤` -/
theorem lx {x : ℤ} (h : -P.M < x ∧ x < P.M) : -P.M ≤ x ∧ x ≤ P.M := ⟨h.1.le, h.2.le⟩

/-- All sides of `P'` lie strictly between `-L ^ 4` and `L ^ 4`. -/
theorem xK_mem (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {y : ℤ} (hy : -P.M ≤ y ∧ y ≤ P.M) :
    -P.L ^ 4 < P.xK S k y ∧ P.xK S k y < P.L ^ 4 := by
  have hM := hP.M_pos
  rcases k with ⟨i, j⟩ | ⟨t, i⟩ | ⟨t, j⟩
  · exact pos_mem hP (dl hP (hP.pE_mem i)) (dl hP (hP.pL_mem j)) (dM hP hy) (dig (by omega))
  · have h1 := sC_mem hP hy
    exact pos_mem hP (dl hP (hP.pE_mem i)) (dM hP h1.1) (dl hP (rho_mem hP hS t)) (dM2 h1.2)
  · have h1 := sD_mem hP hy
    exact pos_mem hP (dM hP h1.1) (dl hP (hP.pL_mem j)) (dl hP (c_mem hP hS t)) (dM2 h1.2)

/-- **A side of `P'` determines the copy and the side of `P`.** -/
theorem xK_inj (hP : P.Good) (hS : P.NodesGood S) {k k' : P.Copy S} {y z : ℤ} (hy : -P.M < y ∧ y < P.M)
    (hz : -P.M < z ∧ z < P.M) (h : P.xK S k y = P.xK S k' z) : k = k' ∧ y = z := by
  have hM := hP.M_pos
  have hk : k = k' := by
    have hsy := sC_mem hP (lx hy)
    have hsz := sC_mem hP (lx hz)
    have hdy := sD_mem hP (lx hy)
    have hdz := sD_mem hP (lx hz)
    have d0 : P.Dig 0 := dig (by omega)
    rcases k with ⟨i, j⟩ | ⟨t, i⟩ | ⟨t, j⟩ <;> rcases k' with ⟨i', j'⟩ | ⟨t', i'⟩ | ⟨t', j'⟩
    · have h1 := (pos_inj (dl hP (hP.pL_mem j)) (dl hP hy) d0 (dl hP (hP.pL_mem j')) (dl hP hz) d0).1 h
      rw [pE_inj hP h1.1, pL_inj hP h1.2.1]
    · have h1 := (pos_inj (dl hP (hP.pL_mem j)) (dl hP hy) d0 (dM hP hsz.1) (dl hP (rho_mem hP hS t')) (dM2 hsz.2)).1 h
      exfalso
      rcases sC_cases (P := P) z with ⟨o, _, h2, h3⟩ | ⟨_, h2, _⟩
      · have h4 := pL_inj hP (h1.2.1.trans h2)
        omega
      · exact gapL_ne hP z j (h2.symm.trans h1.2.1.symm)
    · have h1 := (pos_inj (dl hP (hP.pL_mem j)) (dl hP hy) d0 (dl hP (hP.pL_mem j')) (dl hP (c_mem hP hS t')) (dM2 hdz.2)).1 h
      exfalso
      rcases sD_cases (P := P) z with ⟨o, _, h2, h3⟩ | ⟨_, h2, _⟩
      · omega
      · exact gapE_ne hP z i (h2.symm.trans h1.1.symm)
    · have h1 := (pos_inj (dM hP hsy.1) (dl hP (rho_mem hP hS t)) (dM2 hsy.2) (dl hP (hP.pL_mem j')) (dl hP hz) d0).1 h
      exfalso
      rcases sC_cases (P := P) y with ⟨o, _, h2, h3⟩ | ⟨_, h2, _⟩
      · omega
      · exact gapL_ne hP y j' (h2.symm.trans h1.2.1)
    · have h1 := (pos_inj (dM hP hsy.1) (dl hP (rho_mem hP hS t)) (dM2 hsy.2) (dM hP hsz.1) (dl hP (rho_mem hP hS t'))
        (dM2 hsz.2)).1 h
      rw [pE_inj hP h1.1, hS.rho_inj t t' h1.2.2.1]
    · have h1 := (pos_inj (dM hP hsy.1) (dl hP (rho_mem hP hS t)) (dM2 hsy.2) (dl hP (hP.pL_mem j')) (dl hP (c_mem hP hS t'))
        (dM2 hdz.2)).1 h
      exact absurd h1.2.2.1.symm (c_ne_rho hP hS t' t)
    · have h1 := (pos_inj (dl hP (hP.pL_mem j)) (dl hP (c_mem hP hS t)) (dM2 hdy.2) (dl hP (hP.pL_mem j')) (dl hP hz) d0).1 h
      exfalso
      rcases sD_cases (P := P) y with ⟨o, _, h2, h3⟩ | ⟨_, h2, _⟩
      · omega
      · exact gapE_ne hP y i' (h2.symm.trans h1.1)
    · have h1 := (pos_inj (dl hP (hP.pL_mem j)) (dl hP (c_mem hP hS t)) (dM2 hdy.2) (dM hP hsz.1) (dl hP (rho_mem hP hS t'))
        (dM2 hsz.2)).1 h
      exact absurd h1.2.2.1 (c_ne_rho hP hS t t')
    · have h1 := (pos_inj (dl hP (hP.pL_mem j)) (dl hP (c_mem hP hS t)) (dM2 hdy.2) (dl hP (hP.pL_mem j'))
        (dl hP (c_mem hP hS t')) (dM2 hdz.2)).1 h
      rw [pL_inj hP h1.2.1, hS.c_inj t t' h1.2.2.1]
  subst hk
  have h1 := xK_lt hP hS k (lx hy) (lx hz)
  have h2 := xK_lt hP hS k (lx hz) (lx hy)
  exact ⟨rfl, by omega⟩

/-! ## The windows in the inserted copies -/

/-- The left end of a late window has the last digit `-1`. -/
theorem sC_pL (hP : P.Good) (o : P.O) : (P.sC (P.pL o)).1 = P.pL o ∧ (P.sC (P.pL o)).2 = -1 := by
  have h0 := hP.pqL o
  rcases sC_cases (P := P) (P.pL o) with ⟨o', h1, h2, h3⟩ | ⟨h1, _⟩
  · rcases eq_or_ne o' o with e | e
    · subst e
      omega
    · have h4 := hP.wll o' o e
      omega
  · have h2 := h1 o
    omega

/-- the right end of a late window -/
theorem sC_qL (hP : P.Good) (o : P.O) : (P.sC (P.qL o)).1 = P.pL o ∧ (P.sC (P.qL o)).2 = P.qL o - P.pL o := by
  have h0 := hP.pqL o
  rcases sC_cases (P := P) (P.qL o) with ⟨o', h1, h2, h3⟩ | ⟨h1, _⟩
  · rcases eq_or_ne o' o with e | e
    · subst e
      omega
    · have h4 := hP.wll o' o e
      omega
  · have h2 := h1 o
    omega

/-- the left end of an early window -/
theorem sD_pE (hP : P.Good) (o : P.O) : (P.sD (P.pE o)).1 = P.pE o ∧ (P.sD (P.pE o)).2 = P.pE o - P.qE o := by
  have h0 := hP.pqE o
  rcases sD_cases (P := P) (P.pE o) with ⟨o', h1, h2, h3⟩ | ⟨h1, _⟩
  · rcases eq_or_ne o' o with e | e
    · subst e
      omega
    · have h4 := hP.wee o' o e
      omega
  · have h2 := h1 o
    omega

/-- The right end of an early window has the last digit `1`. -/
theorem sD_qE (hP : P.Good) (o : P.O) : (P.sD (P.qE o)).1 = P.pE o ∧ (P.sD (P.qE o)).2 = 1 := by
  have h0 := hP.pqE o
  rcases sD_cases (P := P) (P.qE o) with ⟨o', h1, h2, h3⟩ | ⟨h1, _⟩
  · rcases eq_or_ne o' o with e | e
    · subst e
      omega
    · have h4 := hP.wee o' o e
      omega
  · have h2 := h1 o
    omega

/-- In a copy `C_(t,i)`, all sides of an early window have the same second digit: the window lies in one gap
between the late windows. -/
theorem sC_ear (hP : P.Good) (o : P.O) {y : ℤ} (h1 : P.pE o ≤ y) (h2 : y ≤ P.qE o) :
    (P.sC y).1 = P.gap P.qL (P.pE o) ∧ (P.sC y).2 = y := by
  have h0 := hP.pE_mem o
  rcases sC_cases (P := P) y with ⟨o', k1, _⟩ | ⟨_, k2, k3⟩
  · have h4 := hP.wel o o'
    omega
  · refine ⟨?_, k3⟩
    rw [k2]
    have h5 := gap_mono P.qL h1
    rcases (gap_facts P.qL y).2.1 with h6 | ⟨o', h6, h7⟩
    · have h8 := (gap_facts P.qL (P.pE o)).2.2
      omega
    · have h8 := (gap_facts P.qL (P.pE o)).1 o'
      have h9 := hP.wel o o'
      have h10 := hP.pqL o'
      omega

/-- In a copy `D_(t,j)`, all sides of a late window have the same first digit: the window lies in one gap between
the early windows. -/
theorem sD_lat (hP : P.Good) (o : P.O) {y : ℤ} (h1 : P.pL o ≤ y) (h2 : y ≤ P.qL o) :
    (P.sD y).1 = P.gap P.qE (P.pL o) ∧ (P.sD y).2 = y := by
  have h0 := hP.pL_mem o
  rcases sD_cases (P := P) y with ⟨o', k1, _⟩ | ⟨_, k2, k3⟩
  · have h4 := hP.wel o' o
    omega
  · refine ⟨?_, k3⟩
    rw [k2]
    have h5 := gap_mono P.qE h1
    rcases (gap_facts P.qE y).2.1 with h6 | ⟨o', h6, h7⟩
    · have h8 := (gap_facts P.qE (P.pL o)).2.2
      omega
    · have h8 := (gap_facts P.qE (P.pL o)).1 o'
      have h9 := hP.wel o' o
      have h10 := hP.pqE o'
      omega

end RectangleCovers.TPlan
