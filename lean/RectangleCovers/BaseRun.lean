module

public import RectangleCovers.Place

/-! # Runs in base states (Lemma 4.1(a))

Lemma 4.1 lists all runs in a base state. The proof here needs only that the pairs in part (a) are runs. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Plan
variable {P : Plan} {σ a b : ℤ}

/-- Let `(a, b)` be a run of `P` in state `σ`. Then `(B_o a, B_o b)` is a run of `P'` in the base state `P.tB o σ`,
unless `b` is the right side of a node whose inserted copy has already run. -/
theorem base_run (hP : P.Good) (h : P.Run σ a b) (o : P.O) (hw : ∀ u, P.tau u < σ → P.rho u ≠ b) :
    P.step.Run (P.tB o σ) (P.xB o a) (P.xB o b) := by
  obtain ⟨hσ, ha, hb⟩ := h.bounds hP
  have hab := h.lt
  have hpq := hP.pq o
  refine ⟨(xB_lt_same hP ha hb).2 hab, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, e⟩ := h.left
    exact ⟨P.bI o i, (act_tB_bI hP hσ i).2 hi, congrArg (P.xB o) e⟩
  · obtain ⟨i, hi, e⟩ := h.right
    exact ⟨P.bI o i, (act_tB_bI hP hσ i).2 hi, congrArg (P.xB o) e⟩
  · refine P.forall_I ?_ ?_
    · intro o' i hi
      rw [r_bI, l_bI]
      have hl := hP.l_mem i
      have hr := hP.r_mem i
      have hpq' := hP.pq o'
      rcases eq_or_ne o' o with e | e
      · subst e
        have h1 := h.apart i ((act_tB_bI hP hσ i).1 hi)
        have e1 := xB_lt_same hP (o := o') hr ha
        have e2 := xB_lt_same hP (o := o') hb hl
        have e3 := xB_lt_same hP (o := o') hl ha
        have e4 := xB_lt_same hP (o := o') hb hr
        omega
      · rcases hP.h1 o' o e with h1 | h1
        · exact Or.inl (xB_lt_of_p hP (by omega) hr ha)
        · exact Or.inr (Or.inl (xB_lt_of_p hP (by omega) hb hl))
    · intro u i hi
      obtain ⟨hu, o', rfl⟩ := (act_tB_cI hP hσ u i).1 hi
      rw [r_cI, l_cI, r_opn, l_opn]
      have hpq' := hP.pq o'
      have e1 := xC_lt_xB hP (o := o) (t := u) ha (hP.q_mem o')
      have e2 := xB_lt_xC hP (o := o) (t := u) hb (hP.p_mem o')
      have e3 := xB_lt_xC hP (o := o) (t := u) ha (hP.p_mem o')
      have e4 := xC_lt_xB hP (o := o) (t := u) hb (hP.q_mem o')
      have h2 : a ≠ P.rho u := h.ne_right hP (P.node u)
      have h3 := hw u hu
      rcases eq_or_ne o' o with e | e
      · subst e; omega
      · rcases hP.h1 o' o e with h1 | h1 <;> omega
  · refine P.forall_I ?_ ?_
    · intro o' i hi h1 h2
      rw [l_bI] at h1
      rw [r_bI] at h2 ⊢
      have hl := hP.l_mem i
      have hr := hP.r_mem i
      have hpq' := hP.pq o'
      rcases eq_or_ne o' o with e | e
      · subst e
        have hi' := (act_tB_bI hP hσ i).1 hi
        have e1 := xB_lt_same hP (o := o') hl ha
        have h3 : a ≤ P.l i := by omega
        obtain ⟨j, hj, j1, j2⟩ := h.join i hi' h3 ((xB_lt_same hP hr hb).1 h2)
        exact ⟨P.bI o' j, (act_tB_bI hP hσ j).2 hj, (xB_lt_same hP (hP.l_mem j) hr).2 j1,
          (xB_lt_same hP hr (hP.r_mem j)).2 j2⟩
      · exfalso
        rcases hP.h1 o' o e with h3 | h3
        · have h4 : P.xB o' (P.l i) < P.xB o a := xB_lt_of_p hP (by omega) hl ha
          omega
        · have h4 : P.xB o b < P.xB o' (P.r i) := xB_lt_of_p hP (by omega) hb hr
          omega
    · intro u i hi h1 h2
      obtain ⟨hu, o', rfl⟩ := (act_tB_cI hP hσ u i).1 hi
      rw [l_cI, l_opn] at h1
      rw [r_cI, r_opn] at h2 ⊢
      have hpq' := hP.pq o'
      have e3 := xC_lt_xB hP (o := o) (t := u) ha (hP.p_mem o')
      have e4 := xC_lt_xB hP (o := o) (t := u) hb (hP.q_mem o')
      rcases eq_or_ne o' o with e | e
      · subst e
        obtain ⟨j, hj, j1, j2⟩ := h.cover hP (x := P.rho u) (by omega) (by omega)
        refine ⟨P.bI o' j, (act_tB_bI hP hσ j).2 hj, ?_, ?_⟩
        · rw [l_bI]
          have e5 := xB_lt_xC hP (o := o') (t := u) (hP.l_mem j) (hP.q_mem o')
          omega
        · rw [r_bI]
          have e5 := xC_lt_xB hP (o := o') (t := u) (hP.r_mem j) (hP.q_mem o')
          omega
      · exfalso
        rcases hP.h1 o' o e with h3 | h3 <;> omega

/-- In this other case, `b = ρ_u` with `τ_u < σ`, the run goes on to the end of a stub: `(B_o a, C_u q_o)` is a run
of `P'` in the same state. -/
theorem base_run_stub (hP : P.Good) (h : P.Run σ a b) (o : P.O) {u : P.N} (hu : P.tau u < σ) (hb : P.rho u = b) :
    P.step.Run (P.tB o σ) (P.xB o a) (P.xC u (P.q o)) := by
  obtain ⟨hσ, ha, hb'⟩ := h.bounds hP
  have hab := h.lt
  have hpq := hP.pq o
  have hp := hP.p_mem o
  have hq := hP.q_mem o
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e1 := xB_lt_xC hP (o := o) (t := u) ha hq
    omega
  · obtain ⟨i, hi, e⟩ := h.left
    exact ⟨P.bI o i, (act_tB_bI hP hσ i).2 hi, congrArg (P.xB o) e⟩
  · exact ⟨P.cI u (P.opn o), (act_tB_cI hP hσ u _).2 ⟨hu, o, rfl⟩, rfl⟩
  · refine P.forall_I ?_ ?_
    · intro o' i hi
      rw [r_bI, l_bI]
      have hl := hP.l_mem i
      have hr := hP.r_mem i
      have hpq' := hP.pq o'
      have e2 := xC_lt_xB hP (o := o') (t := u) hl hq
      have e4 := xC_lt_xB hP (o := o') (t := u) hr hq
      rcases eq_or_ne o' o with e | e
      · subst e
        have h1 := h.apart i ((act_tB_bI hP hσ i).1 hi)
        have e1 := xB_lt_same hP (o := o') hr ha
        have e3 := xB_lt_same hP (o := o') hl ha
        omega
      · rcases hP.h1 o' o e with h1 | h1
        · exact Or.inl (xB_lt_of_p hP (by omega) hr ha)
        · omega
    · intro v i hi
      obtain ⟨hv, o', rfl⟩ := (act_tB_cI hP hσ v i).1 hi
      rw [r_cI, l_cI, r_opn, l_opn]
      have hpq' := hP.pq o'
      have hp' := hP.p_mem o'
      have hq' := hP.q_mem o'
      have e1 := xC_lt_xB hP (o := o) (t := v) ha hq'
      have e3 := xB_lt_xC hP (o := o) (t := v) ha hp'
      have h2 : a ≠ P.rho v := h.ne_right hP (P.node v)
      have h5 : o' = o ∨ P.q o' < P.p o ∨ P.q o < P.p o' := by
        rcases eq_or_ne o' o with e | e
        · exact Or.inl e
        · exact Or.inr (hP.h1 o' o e)
      rcases eq_or_ne v u with e | e
      · subst e
        have e5 := xC_lt_xC hP (t := v) hq hp'
        have e6 := xC_lt_xC hP (t := v) hq hq'
        rcases h5 with h5 | h5
        · subst h5; omega
        · omega
      · have e5 := xC_lt_window hP (o := o') (t := u) (u := v) e.symm hq le_rfl hpq'.le
        have e6 := xC_lt_window hP (o := o') (t := u) (u := v) e.symm hq hpq'.le le_rfl
        have h6 : P.rho v ≠ P.rho u := fun h7 => e (hP.rho_inj v u h7)
        rcases h5 with h5 | h5
        · subst h5; omega
        · omega
  · refine P.forall_I ?_ ?_
    · intro o' i hi h1 h2
      rw [l_bI] at h1
      rw [r_bI] at h2 ⊢
      have hl := hP.l_mem i
      have hr := hP.r_mem i
      have hpq' := hP.pq o'
      rcases eq_or_ne o' o with e | e
      · subst e
        have hi' := (act_tB_bI hP hσ i).1 hi
        have e1 := xB_lt_same hP (o := o') hl ha
        have e2 := xB_lt_xC hP (o := o') (t := u) hr hq
        have h3 : a ≤ P.l i := by omega
        rcases lt_or_ge (P.r i) b with h4 | h4
        · obtain ⟨j, hj, j1, j2⟩ := h.join i hi' h3 h4
          exact ⟨P.bI o' j, (act_tB_bI hP hσ j).2 hj, (xB_lt_same hP (hP.l_mem j) hr).2 j1,
            (xB_lt_same hP hr (hP.r_mem j)).2 j2⟩
        · refine ⟨P.cI u (P.opn o'), (act_tB_cI hP hσ u _).2 ⟨hu, o', rfl⟩, ?_, h2⟩
          rw [l_cI, l_opn]
          have e5 := xC_lt_xB hP (o := o') (t := u) hr hp
          omega
      · exfalso
        rcases hP.h1 o' o e with h3 | h3
        · have h4 : P.xB o' (P.l i) < P.xB o a := xB_lt_of_p hP (by omega) hl ha
          omega
        · have e5 := xC_lt_xB hP (o := o') (t := u) hr hq
          omega
    · intro v i hi h1 h2
      obtain ⟨hv, o', rfl⟩ := (act_tB_cI hP hσ v i).1 hi
      rw [l_cI, l_opn] at h1
      rw [r_cI, r_opn] at h2 ⊢
      have hpq' := hP.pq o'
      have hp' := hP.p_mem o'
      have hq' := hP.q_mem o'
      have e3 := xC_lt_xB hP (o := o) (t := v) ha hp'
      have h5 : o' = o ∨ P.q o' < P.p o ∨ P.q o < P.p o' := by
        rcases eq_or_ne o' o with e | e
        · exact Or.inl e
        · exact Or.inr (hP.h1 o' o e)
      rcases eq_or_ne v u with e | e
      · exfalso
        subst e
        have e6 := xC_lt_xC hP (t := v) hq' hq
        rcases h5 with h5 | h5
        · subst h5; omega
        · omega
      · have e6 := window_lt_xC hP (o := o') (t := u) (u := v) e.symm hq hpq'.le le_rfl
        rcases h5 with h5 | h5
        swap
        · exfalso; omega
        subst h5
        have h7 : a ≤ P.rho v := by omega
        have h8 : P.rho v < b := by omega
        obtain ⟨j, hj, j1, j2⟩ := h.cover hP h7 h8
        refine ⟨P.bI o' j, (act_tB_bI hP hσ j).2 hj, ?_, ?_⟩
        · rw [l_bI]
          have e5 := xB_lt_xC hP (o := o') (t := v) (hP.l_mem j) hq
          omega
        · rw [r_bI]
          have e5 := xC_lt_xB hP (o := o') (t := v) (hP.r_mem j) hq
          omega

end RectangleCovers.Plan
