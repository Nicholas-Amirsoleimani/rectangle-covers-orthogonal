module

public import RectangleCovers.Place

/-! # `P'` is admissible: all conditions except (H3) and (H5) (Section 4.2) -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Plan
variable {P : Plan}

/-! ## The new numbers

The sides and events of `P'` lie in `[0, L ^ 3)`. -/

theorem xB_mem (hP : P.Good) (o : P.O) {x : ℤ} (hx : 0 ≤ x ∧ x < P.M) : 0 ≤ P.xB o x ∧ P.xB o x < P.L ^ 3 :=
  pos_mem (lt_L (hP.p_mem o)) (lt_L hx) (one_lt_L hx)

theorem xC_mem (hP : P.Good) (t : P.N) {y : ℤ} (hy : 0 ≤ y ∧ y < P.M) : 0 ≤ P.xC t y ∧ P.xC t y < P.L ^ 3 := by
  have h1 := (base_mem hP hy).1
  have h2 : 0 ≤ P.base y ∧ P.base y < P.M := ⟨h1.1, h1.2.trans_lt hy.2⟩
  exact pos_mem (lt_L h2) (lt_L (hP.rho_mem t)) (off_mem hP hy)

theorem tB_mem (hP : P.Good) (o : P.O) {x : ℤ} (hx : 0 ≤ x ∧ x < P.M) : 0 ≤ P.tB o x ∧ P.tB o x < P.L ^ 3 :=
  pos_mem (lt_L hx) (zero_lt_L hx) (lt_L (hP.p_mem o))

theorem tC_mem (hP : P.Good) (t : P.N) {y : ℤ} (hy : 0 ≤ y ∧ y < P.M) : 0 ≤ P.tC t y ∧ P.tC t y < P.L ^ 3 :=
  pos_mem (lt_L (hP.tau_mem t)) (one_lt_L hy) (lt_L hy)

theorem tZ_mem (hP : P.Good) (t : P.N) {y : ℤ} (hy : 0 ≤ y ∧ y < P.M) : 0 ≤ P.tZ t y ∧ P.tZ t y < P.L ^ 3 := by
  have hL : P.L = P.M + 2 := rfl
  have h1 : 0 ≤ P.M ∧ P.M < P.L := by omega
  exact pos_mem h1 (lt_L (hP.rho_mem t)) (lt_L hy)

/-- All events come before `pos M 0 0`, except the postponed ends (`le_tZ`). -/
theorem tB_lt (hP : P.Good) (o : P.O) {x : ℤ} (hx : 0 ≤ x ∧ x < P.M) : P.tB o x < P.pos P.M 0 0 :=
  (pos_lt (P := P) (zero_lt_L hx) (lt_L (hP.p_mem o)) (zero_lt_L hx) (zero_lt_L hx)).2 (Or.inl hx.2)

theorem tC_lt (hP : P.Good) (t : P.N) {y : ℤ} (hy : 0 ≤ y ∧ y < P.M) : P.tC t y < P.pos P.M 0 0 :=
  (pos_lt (P := P) (one_lt_L hy) (lt_L hy) (zero_lt_L hy) (zero_lt_L hy)).2 (Or.inl (hP.tau_mem t).2)

theorem le_tZ (hP : P.Good) (t : P.N) {y : ℤ} (hy : 0 ≤ y ∧ y < P.M) : P.pos P.M 0 0 ≤ P.tZ t y := by
  have h := pos_lt (P := P) (u := P.M) (u' := P.M) (lt_L (hP.rho_mem t)) (lt_L hy) (zero_lt_L hy) (zero_lt_L hy)
  have h1 := hP.rho_mem t
  show P.pos P.M 0 0 ≤ P.pos P.M (P.rho t) y
  omega

/-! ## The conditions of `Good` for `P'` -/

theorem step_lr (hP : P.Good) : ∀ i, P.step.l i < P.step.r i := by
  refine P.forall_I ?_ ?_
  · intro o i
    exact (xB_lt_same hP (hP.l_mem i) (hP.r_mem i)).2 (hP.lr i)
  · intro t i
    exact (xC_lt_xC hP (hP.l_mem i) (hP.r_mem i)).2 (hP.lr i)

theorem step_se (hP : P.Good) : ∀ i, P.step.s i < P.step.e i := by
  refine P.forall_I ?_ ?_
  · intro o i
    have h := hP.s_mem i
    exact (pos_lt (P := P) (zero_lt_L h) (lt_L (hP.p_mem o)) (zero_lt_L h) (lt_L (hP.p_mem o))).2 (Or.inl (hP.se i))
  · intro t i
    by_cases h : ∃ o, P.opn o = i
    · obtain ⟨o, rfl⟩ := h
      rw [s_cI, e_stub]
      exact (tC_lt hP t (hP.s_mem _)).trans_le (le_tZ hP t (hP.p_mem o))
    · rw [s_cI, e_cI P t i fun o ho => h ⟨o, ho⟩]
      have h1 := hP.s_mem i
      exact (pos_lt (P := P) (one_lt_L h1) (lt_L h1) (one_lt_L h1) (lt_L (hP.e_mem i))).2
        (Or.inr ⟨rfl, Or.inr ⟨rfl, hP.se i⟩⟩)

/-- the sides lie in `[0, M')`, where `M' = L ^ 3` -/
theorem step_X_mem (hP : P.Good) : ∀ i, 0 ≤ P.step.l i ∧ P.step.r i < P.step.M := by
  refine P.forall_I ?_ ?_
  · intro o i
    exact ⟨(xB_mem hP o (hP.l_mem i)).1, (xB_mem hP o (hP.r_mem i)).2⟩
  · intro t i
    exact ⟨(xC_mem hP t (hP.l_mem i)).1, (xC_mem hP t (hP.r_mem i)).2⟩

/-- the events lie in `[0, M')` -/
theorem step_T_mem (hP : P.Good) : ∀ i, 0 ≤ P.step.s i ∧ P.step.e i < P.step.M := by
  refine P.forall_I ?_ ?_
  · intro o i
    exact ⟨(tB_mem hP o (hP.s_mem i)).1, (tB_mem hP o (hP.e_mem i)).2⟩
  · intro t i
    refine ⟨(tC_mem hP t (hP.s_mem i)).1, ?_⟩
    by_cases h : ∃ o, P.opn o = i
    · obtain ⟨o, rfl⟩ := h
      rw [e_stub]
      exact (tZ_mem hP t (hP.p_mem o)).2
    · rw [e_cI P t i fun o ho => h ⟨o, ho⟩]
      exact (tC_mem hP t (hP.e_mem i)).2

theorem step_sides (hP : P.Good) : ∀ i j, P.step.l i ≠ P.step.r j := by
  refine P.forall_I ?_ ?_
  · intro o i
    refine P.forall_I ?_ ?_
    · intro o' j h
      exact hP.sides i j ((xB_inj hP (hP.l_mem i) (hP.r_mem j)).1 h).2
    · intro t j
      exact xB_ne_xC hP (hP.l_mem i) (hP.r_mem j)
  · intro t i
    refine P.forall_I ?_ ?_
    · intro o j
      exact (xB_ne_xC hP (hP.r_mem j) (hP.l_mem i)).symm
    · intro u j h
      exact hP.sides i j ((xC_inj hP (hP.l_mem i) (hP.r_mem j)).1 h).2

theorem step_events (hP : P.Good) : ∀ i j, P.step.s i ≠ P.step.e j := by
  refine P.forall_I ?_ ?_
  · intro o i
    have hs := hP.s_mem i
    refine P.forall_I ?_ ?_
    · intro o' j h
      have he := hP.e_mem j
      have h1 := (pos_inj (P := P) (zero_lt_L hs) (lt_L (hP.p_mem o)) (zero_lt_L hs) (lt_L (hP.p_mem o'))).1 h
      exact hP.events i j h1.1
    · intro t j
      by_cases h : ∃ o, P.opn o = j
      · obtain ⟨o', rfl⟩ := h
        rw [s_bI, e_stub]
        exact ne_of_lt ((tB_lt hP o hs).trans_le (le_tZ hP t (hP.p_mem o')))
      · rw [s_bI, e_cI P t j fun o ho => h ⟨o, ho⟩]
        intro h1
        have h2 := (pos_inj (P := P) (zero_lt_L hs) (lt_L (hP.p_mem o)) (one_lt_L hs) (lt_L (hP.e_mem j))).1 h1
        have h3 := h2.2.1
        omega
  · intro t i
    have hs := hP.s_mem i
    refine P.forall_I ?_ ?_
    · intro o j h
      have h2 := (pos_inj (P := P) (one_lt_L hs) (lt_L hs) (zero_lt_L hs) (lt_L (hP.p_mem o))).1 h
      have h3 := h2.2.1
      omega
    · intro u j
      by_cases h : ∃ o, P.opn o = j
      · obtain ⟨o', rfl⟩ := h
        rw [s_cI, e_stub]
        exact ne_of_lt ((tC_lt hP t hs).trans_le (le_tZ hP u (hP.p_mem o')))
      · rw [s_cI, e_cI P u j fun o ho => h ⟨o, ho⟩]
        intro h1
        have h2 := (pos_inj (P := P) (one_lt_L hs) (lt_L hs) (one_lt_L hs) (lt_L (hP.e_mem j))).1 h1
        exact hP.events i j h2.2.2

theorem step_rho_inj (hP : P.Good) : ∀ t u, P.step.rho t = P.step.rho u → t = u := by
  refine P.forall_N ?_ ?_
  · intro o u
    refine P.forall_N ?_ ?_
    · intro o' u' h
      obtain ⟨h1, h2⟩ := (xB_inj hP (hP.rho_mem u) (hP.rho_mem u')).1 h
      have h3 := hP.rho_inj u u' h2
      rw [h1, h3]
    · intro t u' h
      exact absurd h (xB_ne_xC hP (hP.rho_mem u) (hP.rho_mem u'))
  · intro t u
    refine P.forall_N ?_ ?_
    · intro o u' h
      exact absurd h.symm (xB_ne_xC hP (hP.rho_mem u') (hP.rho_mem u))
    · intro t' u' h
      obtain ⟨h1, h2⟩ := (xC_inj hP (hP.rho_mem u) (hP.rho_mem u')).1 h
      have h3 := hP.rho_inj u u' h2
      rw [h1, h3]

theorem step_tau_inj (hP : P.Good) : ∀ t u, P.step.tau t = P.step.tau u → t = u := by
  refine P.forall_N ?_ ?_
  · intro o u
    have hs := hP.tau_mem u
    refine P.forall_N ?_ ?_
    · intro o' u' h
      have h1 := (pos_inj (P := P) (zero_lt_L hs) (lt_L (hP.p_mem o)) (zero_lt_L hs) (lt_L (hP.p_mem o'))).1 h
      have h2 := p_inj hP h1.2.2
      have h3 := hP.tau_inj u u' h1.1
      rw [h2, h3]
    · intro t u' h
      have h1 := (pos_inj (P := P) (zero_lt_L hs) (lt_L (hP.p_mem o)) (one_lt_L hs) (lt_L (hP.tau_mem u'))).1 h
      have h2 := h1.2.1
      omega
  · intro t u
    have hs := hP.tau_mem u
    refine P.forall_N ?_ ?_
    · intro o u' h
      have h1 := (pos_inj (P := P) (one_lt_L hs) (lt_L hs) (zero_lt_L hs) (lt_L (hP.p_mem o))).1 h
      have h2 := h1.2.1
      omega
    · intro t' u' h
      have h1 := (pos_inj (P := P) (one_lt_L hs) (lt_L hs) (one_lt_L hs) (lt_L (hP.tau_mem u'))).1 h
      have h2 := hP.tau_inj t t' h1.1
      have h3 := hP.tau_inj u u' h1.2.2
      rw [h2, h3]

/-- (H1): the windows of different stubs are disjoint -/
theorem step_h1 (hP : P.Good) : ∀ o o', o ≠ o' → P.step.q o < P.step.p o' ∨ P.step.q o' < P.step.p o := by
  refine P.forall_O ?_
  intro t o
  refine P.forall_O ?_
  intro t' o' h
  rw [q_stub, p_stub, q_stub, p_stub]
  have hpq := hP.pq o
  have hpq' := hP.pq o'
  rcases eq_or_ne t t' with e | e
  · subst e
    have h1 : o ≠ o' := fun e => h (by rw [e])
    have e1 := xC_lt_xC hP (t := t) (hP.q_mem o) (hP.p_mem o')
    have e2 := xC_lt_xC hP (t := t) (hP.q_mem o') (hP.p_mem o)
    have h2 := hP.h1 o o' h1
    omega
  · have hrho : P.rho t ≠ P.rho t' := fun h1 => e (hP.rho_inj t t' h1)
    have e1 := xC_lt_window hP (o := o') e (hP.q_mem o) le_rfl hpq'.le
    have e2 := xC_lt_window hP (o := o) e.symm (hP.q_mem o') le_rfl hpq.le
    rcases eq_or_ne o o' with e3 | e3
    · subst e3
      omega
    · have h2 := hP.h1 o o' e3
      omega

/-- (H2), first part -/
theorem step_h2s (hP : P.Good) : ∀ i, P.step.s i ≤ P.step.E := by
  refine P.forall_I ?_ ?_
  · intro o i
    have h := tB_lt hP o (hP.s_mem i)
    rw [s_bI, E_step]
    omega
  · intro t i
    have h := tC_lt hP t (hP.s_mem i)
    rw [s_cI, E_step]
    omega

/-- (H2), second part -/
theorem step_h2e (hP : P.Good) : ∀ i, (∀ o, P.step.opn o ≠ i) → P.step.e i ≤ P.step.E := by
  refine P.forall_I ?_ ?_
  · intro o i _
    have h := tB_lt hP o (hP.e_mem i)
    rw [e_bI, E_step]
    omega
  · intro t i h1
    have h := tC_lt hP t (hP.e_mem i)
    have h2 : ∀ o, P.opn o ≠ i := fun o ho => h1 (P.stub t o) (by rw [opn_stub, ho])
    rw [e_cI P t i h2, E_step]
    omega

/-- (H2), third part -/
theorem step_h2o (hP : P.Good) : ∀ o, P.step.E < P.step.e (P.step.opn o) := by
  refine P.forall_O ?_
  intro t o
  have h := le_tZ hP t (hP.p_mem o)
  rw [opn_stub, e_stub, E_step]
  omega

end RectangleCovers.Plan
