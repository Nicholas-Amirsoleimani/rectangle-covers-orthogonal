module

public import RectangleCovers.BaseRun
public import RectangleCovers.InsRun
public import RectangleCovers.StepFields

/-! # `P'` is admissible: (H3), (H5), and the result (Section 4.2) -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Plan
variable {P : Plan}

/-! ## (H3) -/

/-- For a node `B_o u` the run is given by Lemma 4.1(a), for a node `C_t u` by Lemma 4.2(a), both
applied to the run that ends at `ρ_u` in state `τ_u` of `P`. -/
theorem step_h3 (hP : P.Good) : ∀ t, ∃ c, P.step.Run (P.step.tau t) c (P.step.rho t) := by
  refine P.forall_N ?_ ?_
  · intro o u
    obtain ⟨c, hc⟩ := hP.h3 u
    have h1 : ∀ v, P.tau v < P.tau u → P.rho v ≠ P.rho u := by
      intro v hv e
      have h2 := hP.rho_inj v u e
      subst h2
      exact lt_irrefl _ hv
    exact ⟨P.xB o c, base_run hP hc o h1⟩
  · intro t u
    obtain ⟨c, hc⟩ := hP.h3 u
    obtain ⟨c', hc'⟩ := hP.h3 t
    have hE : P.tau u ≤ P.E := hP.h2s _
    by_cases h : ∃ o, P.p o = c
    · obtain ⟨o, rfl⟩ := h
      exact ⟨P.xB o c', ins_run_open hP hc hE hc'⟩
    · exact ⟨P.xC t c, ins_run hP hc hE (fun o ho => h ⟨o, ho⟩) t⟩

/-! ## (H5) -/

/-- A map that respects the relations takes paths to paths. -/
theorem path_lift {α β : Type} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → p (f a) (f b)) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen p (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.tail (h _ _ h2)

theorem Meet.symm {i j : P.I} (h : P.Meet i j) : P.Meet j i := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem tB_lt_tB (hP : P.Good) (o : P.O) {x y : ℤ} (hx : 0 ≤ x ∧ x < P.M) (h : x < y) : P.tB o x < P.tB o y :=
  (pos_lt (P := P) (zero_lt_L hx) (lt_L (hP.p_mem o)) (zero_lt_L hx) (lt_L (hP.p_mem o))).2 (Or.inl h)

theorem tC_lt_e (hP : P.Good) (t : P.N) {x : ℤ} (hx : 0 ≤ x ∧ x < P.M) {j : P.I} (h : x < P.e j) :
    P.tC t x < P.step.e (P.cI t j) := by
  by_cases h1 : ∃ o, P.opn o = j
  · obtain ⟨o, rfl⟩ := h1
    rw [e_stub]
    exact (tC_lt hP t hx).trans_le (le_tZ hP t (hP.p_mem o))
  · rw [e_cI P t j fun o ho => h1 ⟨o, ho⟩]
    exact (pos_lt (P := P) (one_lt_L hx) (lt_L hx) (one_lt_L hx) (lt_L (hP.e_mem j))).2
      (Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩)

/-- Rectangles that meet in `P` also meet in every base copy. -/
theorem meet_bI (hP : P.Good) (o : P.O) {i j : P.I} (h : P.Meet i j) : P.step.Meet (P.bI o i) (P.bI o j) :=
  ⟨(xB_lt_same hP (hP.l_mem i) (hP.r_mem j)).2 h.1, (xB_lt_same hP (hP.l_mem j) (hP.r_mem i)).2 h.2.1,
    tB_lt_tB hP o (hP.s_mem i) h.2.2.1, tB_lt_tB hP o (hP.s_mem j) h.2.2.2⟩

/-- Rectangles that meet in `P` also meet in every inserted copy. -/
theorem meet_cI (hP : P.Good) (t : P.N) {i j : P.I} (h : P.Meet i j) : P.step.Meet (P.cI t i) (P.cI t j) :=
  ⟨(xC_lt_xC hP (hP.l_mem i) (hP.r_mem j)).2 h.1, (xC_lt_xC hP (hP.l_mem j) (hP.r_mem i)).2 h.2.1,
    tC_lt_e hP t (hP.s_mem i) h.2.2.1, tC_lt_e hP t (hP.s_mem j) h.2.2.2⟩

/-- The node `B_o t` and the stub `C_t x_o` meet. In this way every inserted copy is connected with every base
copy. -/
theorem meet_node_stub (hP : P.Good) (o : P.O) (t : P.N) :
    P.step.Meet (P.bI o (P.node t)) (P.cI t (P.opn o)) := by
  have hs := hP.s_mem (P.node t)
  have hs' := hP.s_mem (P.opn o)
  have h1 : P.l (P.node t) ≤ P.rho t := (hP.lr (P.node t)).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (xB_lt_xC hP (o := o) (t := t) (hP.l_mem (P.node t)) (hP.q_mem o)).2
      (Or.inr (Or.inr ⟨hP.pq o, le_rfl, h1⟩))
  · exact (xC_lt_xB hP (o := o) (t := t) (hP.rho_mem t) (hP.p_mem o)).2 (Or.inr (Or.inl ⟨rfl, le_rfl⟩))
  · rw [s_bI, e_stub]
    exact (tB_lt hP o hs).trans_le (le_tZ hP t (hP.p_mem o))
  · exact (pos_lt (P := P) (one_lt_L hs) (lt_L hs') (zero_lt_L hs) (lt_L (hP.p_mem o))).2 (Or.inl (hP.se (P.node t)))

theorem step_h5 (hP : P.Good) : ∀ i j, Relation.ReflTransGen P.step.Meet i j := by
  have hB : ∀ o i j, Relation.ReflTransGen P.step.Meet (P.bI o i) (P.bI o j) := fun o i j =>
    path_lift (P.bI o) (fun _ _ h => meet_bI hP o h) (hP.h5 i j)
  have hC : ∀ t i j, Relation.ReflTransGen P.step.Meet (P.cI t i) (P.cI t j) := fun t i j =>
    path_lift (P.cI t) (fun _ _ h => meet_cI hP t h) (hP.h5 i j)
  have hBC : ∀ o t i j, Relation.ReflTransGen P.step.Meet (P.bI o i) (P.cI t j) := fun o t i j =>
    ((hB o i (P.node t)).tail (meet_node_stub hP o t)).trans (hC t (P.opn o) j)
  have hCB : ∀ o t i j, Relation.ReflTransGen P.step.Meet (P.cI t j) (P.bI o i) := fun o t i j =>
    ((hC t j (P.opn o)).tail (meet_node_stub hP o t).symm).trans (hB o (P.node t) i)
  obtain ⟨t₀⟩ := hP.neN
  obtain ⟨o₀⟩ := hP.neO
  refine P.forall_I ?_ ?_
  · intro o i
    refine P.forall_I ?_ ?_
    · intro o' j
      exact (hBC o t₀ i i).trans (hCB o' t₀ j i)
    · intro t j
      exact hBC o t i j
  · intro t i
    refine P.forall_I ?_ ?_
    · intro o j
      exact hCB o t j i
    · intro u j
      exact (hCB o₀ t i i).trans (hBC o₀ u i j)

/-! ## The result -/

/-- **Proposition 3.3, first part:** if `P` is admissible, then so is `P'`. -/
theorem Good.step (hP : P.Good) : P.step.Good where
  lr := step_lr hP
  se := step_se hP
  l0 := fun i => (step_X_mem hP i).1
  rM := fun i => (step_X_mem hP i).2
  s0 := fun i => (step_T_mem hP i).1
  eM := fun i => (step_T_mem hP i).2
  sides := step_sides hP
  events := step_events hP
  rho_inj := step_rho_inj hP
  tau_inj := step_tau_inj hP
  h1 := step_h1 hP
  h2s := step_h2s hP
  h2e := step_h2e hP
  h2o := step_h2o hP
  h3 := step_h3 hP
  h5 := step_h5 hP
  neN := hP.neN.elim fun t => ⟨P.cN t t⟩
  neO := hP.neN.elim fun t => hP.neO.elim fun o => ⟨P.stub t o⟩

end RectangleCovers.Plan
