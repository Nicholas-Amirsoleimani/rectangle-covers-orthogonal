module

public import RectangleCovers.Place

/-! # Runs in inserted states (Lemma 4.2(a))

Lemma 4.2 lists all runs in an inserted state `(t, σ)`. The proof here needs only that the pairs in part (a)
are runs. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Plan
variable {P : Plan} {σ a b c : ℤ}

/-! ## The condition `join`

Let `(a, b)` be a run of `P` in state `σ`, and look at the run of `P'` in the inserted state `(t, σ)` that is to
be found. If an active rectangle inside this run ends before the right end of the run, another active
rectangle must go on there. There are three cases: the rectangle that ends belongs to `C_t` itself
(`goes_on_cI`), or to a base copy (`goes_on_bI`), or it is a stub of another inserted copy (`goes_on_stub`). -/

/-- If `q_o` lies inside a run of `P`, then an active rectangle covers the columns on both sides of `q_o`. -/
theorem Run.over_q (hP : P.Good) (h : P.Run σ a b) {o : P.O} (h1 : a ≤ P.q o) (h2 : P.q o < b) :
    ∃ j, P.Act σ j ∧ P.l j < P.q o ∧ P.q o < P.r j := by
  obtain ⟨j, hj, j1, j2⟩ := h.cover hP h1 h2
  have h3 : P.l j ≠ P.q o := hP.sides j (P.opn o)
  exact ⟨j, hj, by omega, j2⟩

/-- If `p_o` lies inside a run of `P`, then an active rectangle covers the columns on both sides of `p_o`. -/
theorem Run.over_p (hP : P.Good) (h : P.Run σ a b) {o : P.O} (h1 : a < P.p o) (h2 : P.p o < b) :
    ∃ j, P.Act σ j ∧ P.l j < P.p o ∧ P.p o < P.r j := by
  obtain ⟨j, hj, j1, j2⟩ := h.cover hP (x := P.p o - 1) (by omega) (by omega)
  have h3 : P.p o ≠ P.r j := hP.sides (P.opn o) j
  exact ⟨j, hj, by omega, by omega⟩

/-- The rectangle that ends is `C_t i`. -/
theorem goes_on_cI (hP : P.Good) (h : P.Run σ a b) (hσ : 0 ≤ σ ∧ σ ≤ P.E) (t : P.N) {i : P.I} (hi : P.Act σ i)
    (h1 : a ≤ P.l i) (h2 : P.r i < b) :
    ∃ j, P.step.Act (P.tC t σ) j ∧ P.step.l j < P.xC t (P.r i) ∧ P.xC t (P.r i) < P.step.r j := by
  obtain ⟨j, hj, j1, j2⟩ := h.join i hi h1 h2
  exact ⟨P.cI t j, (act_tC_cI hP hσ t j).2 (Or.inl ⟨rfl, hj⟩), (xC_lt_xC hP (hP.l_mem j) (hP.r_mem i)).2 j1,
    (xC_lt_xC hP (hP.r_mem i) (hP.r_mem j)).2 j2⟩

/-- The rectangle that ends is `B_o i`, and the run `(a, b)` does not begin at `p_o`. Here `(c, ρ_t)` is the run
in (H3). -/
theorem goes_on_bI (hP : P.Good) (h : P.Run σ a b) (hσ : 0 ≤ σ ∧ σ ≤ P.E) {t : P.N}
    (hc : P.Run (P.tau t) c (P.rho t)) {o : P.O} (hao : P.p o ≠ a) {i : P.I} (hi : P.Act (P.tau t) i)
    (h1 : P.xC t a ≤ P.xB o (P.l i)) (h2 : P.xB o (P.r i) < P.xC t b) :
    ∃ j, P.step.Act (P.tC t σ) j ∧ P.step.l j < P.xB o (P.r i) ∧ P.xB o (P.r i) < P.step.r j := by
  obtain ⟨_, ha, hb⟩ := h.bounds hP
  have hpq := hP.pq o
  have hli := hP.lr i
  have hl := hP.l_mem i
  have hr := hP.r_mem i
  have hcr := hc.lt
  have k := hc.apart i hi
  have hbp : b ≠ P.p o := h.ne_left hP (P.opn o)
  have e1 := xB_lt_xC hP (o := o) (t := t) hl ha
  have e2 := xB_lt_xC hP (o := o) (t := t) hr hb
  rcases le_or_gt (P.r i) (P.rho t) with h3 | h3
  · obtain ⟨j, hj, j1, j2⟩ := h.over_p hP (o := o) (by omega) (by omega)
    refine ⟨P.cI t j, (act_tC_cI hP hσ t j).2 (Or.inl ⟨rfl, hj⟩), ?_, ?_⟩
    · rw [l_cI]
      have e3 := xC_lt_xB hP (o := o) (t := t) hr (hP.l_mem j)
      omega
    · rw [r_cI]
      have e3 := xB_lt_xC hP (o := o) (t := t) hr (hP.r_mem j)
      omega
  · obtain ⟨j, hj, j1, j2⟩ := h.over_q hP (o := o) (by omega) (by omega)
    refine ⟨P.cI t j, (act_tC_cI hP hσ t j).2 (Or.inl ⟨rfl, hj⟩), ?_, ?_⟩
    · rw [l_cI]
      have e3 := xC_lt_xB hP (o := o) (t := t) hr (hP.l_mem j)
      omega
    · rw [r_cI]
      have e3 := xB_lt_xC hP (o := o) (t := t) hr (hP.r_mem j)
      omega

/-- The rectangle that ends is the stub `C_u x_o` of another node `u`, and the run `(a, b)` does not begin at
`p_o`. -/
theorem goes_on_stub (hP : P.Good) (h : P.Run σ a b) (hσ : 0 ≤ σ ∧ σ ≤ P.E) {t u : P.N} (htu : t ≠ u)
    {o : P.O} (hao : P.p o ≠ a) (h1 : P.xC t a ≤ P.xC u (P.p o)) (h2 : P.xC u (P.q o) < P.xC t b) :
    ∃ j, P.step.Act (P.tC t σ) j ∧ P.step.l j < P.xC u (P.q o) ∧ P.xC u (P.q o) < P.step.r j := by
  obtain ⟨_, ha, hb⟩ := h.bounds hP
  have hpq := hP.pq o
  have hbp : b ≠ P.p o := h.ne_left hP (P.opn o)
  have hrho : P.rho t ≠ P.rho u := fun e => htu (hP.rho_inj t u e)
  have e1 := window_lt_xC hP (o := o) htu ha le_rfl hpq.le
  have e2 := window_lt_xC hP (o := o) htu hb hpq.le le_rfl
  rcases lt_or_ge (P.rho u) (P.rho t) with h3 | h3
  · obtain ⟨j, hj, j1, j2⟩ := h.over_p hP (o := o) (by omega) (by omega)
    refine ⟨P.cI t j, (act_tC_cI hP hσ t j).2 (Or.inl ⟨rfl, hj⟩), ?_, ?_⟩
    · rw [l_cI]
      have e3 := xC_lt_window hP (o := o) htu (hP.l_mem j) hpq.le le_rfl
      omega
    · rw [r_cI]
      have e3 := window_lt_xC hP (o := o) htu (hP.r_mem j) hpq.le le_rfl
      omega
  · obtain ⟨j, hj, j1, j2⟩ := h.over_q hP (o := o) (by omega) (by omega)
    refine ⟨P.cI t j, (act_tC_cI hP hσ t j).2 (Or.inl ⟨rfl, hj⟩), ?_, ?_⟩
    · rw [l_cI]
      have e3 := xC_lt_window hP (o := o) htu (hP.l_mem j) hpq.le le_rfl
      omega
    · rw [r_cI]
      have e3 := window_lt_xC hP (o := o) htu (hP.r_mem j) hpq.le le_rfl
      omega

/-! ## Lemma 4.2(a) -/

/-- Let `(a, b)` be a run of `P` in a state `σ ≤ E`. If `a` is not the left side of an open rectangle, then
`(C_t a, C_t b)` is a run of `P'` in the inserted state `(t, σ)`. -/
theorem ins_run (hP : P.Good) (h : P.Run σ a b) (hσ : σ ≤ P.E) (ha : ∀ o, P.p o ≠ a) (t : P.N) :
    P.step.Run (P.tC t σ) (P.xC t a) (P.xC t b) := by
  obtain ⟨hσ', ha', hb⟩ := h.bounds hP
  have hσ0 : 0 ≤ σ ∧ σ ≤ P.E := ⟨hσ'.1, hσ⟩
  obtain ⟨c, hc⟩ := hP.h3 t
  have hcr := hc.lt
  refine ⟨(xC_lt_xC hP ha' hb).2 h.lt, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, e⟩ := h.left
    exact ⟨P.cI t i, (act_tC_cI hP hσ0 t i).2 (Or.inl ⟨rfl, hi⟩), congrArg (P.xC t) e⟩
  · obtain ⟨i, hi, e⟩ := h.right
    exact ⟨P.cI t i, (act_tC_cI hP hσ0 t i).2 (Or.inl ⟨rfl, hi⟩), congrArg (P.xC t) e⟩
  · refine P.forall_I ?_ ?_
    · intro o i hi
      rw [r_bI, l_bI]
      have hl := hP.l_mem i
      have hr := hP.r_mem i
      have hpq := hP.pq o
      have k := hc.apart i ((act_tC_bI hP hσ0 o i).1 hi)
      have h1 := ha o
      have h2 : b ≠ P.p o := h.ne_left hP (P.opn o)
      have h3 : a ≠ P.q o := h.ne_right hP (P.opn o)
      have hab := h.lt
      have e1 := xB_lt_xC hP (o := o) (t := t) hr ha'
      have e2 := xC_lt_xB hP (o := o) (t := t) hl hb
      have e3 := xB_lt_xC hP (o := o) (t := t) hl ha'
      have e4 := xC_lt_xB hP (o := o) (t := t) hr hb
      omega
    · intro u i hi
      rw [r_cI, l_cI]
      rcases (act_tC_cI hP hσ0 u i).1 hi with ⟨e, hi'⟩ | ⟨hu, o, e⟩
      · subst e
        have k := h.apart i hi'
        have hl := hP.l_mem i
        have hr := hP.r_mem i
        have e1 := xC_lt_xC hP (t := u) hr ha'
        have e2 := xC_lt_xC hP (t := u) hb hl
        have e3 := xC_lt_xC hP (t := u) hl ha'
        have e4 := xC_lt_xC hP (t := u) hb hr
        omega
      · subst e
        rw [r_opn, l_opn]
        have htu : t ≠ u := fun e => by subst e; exact lt_irrefl _ hu
        have hrho : P.rho t ≠ P.rho u := fun e => htu (hP.rho_inj t u e)
        have hpq := hP.pq o
        have h1 := ha o
        have h2 : b ≠ P.p o := h.ne_left hP (P.opn o)
        have hab := h.lt
        have e1 := window_lt_xC hP (o := o) htu ha' hpq.le le_rfl
        have e2 := xC_lt_window hP (o := o) htu hb le_rfl hpq.le
        have e3 := window_lt_xC hP (o := o) htu ha' le_rfl hpq.le
        have e4 := xC_lt_window hP (o := o) htu hb hpq.le le_rfl
        omega
  · refine P.forall_I ?_ ?_
    · intro o i hi h1 h2
      exact goes_on_bI hP h hσ0 hc (ha o) ((act_tC_bI hP hσ0 o i).1 hi) h1 h2
    · intro u i hi h1 h2
      rcases (act_tC_cI hP hσ0 u i).1 hi with ⟨e, hi'⟩ | ⟨hu, o, e⟩
      · subst e
        rw [l_cI] at h1
        rw [r_cI] at h2 ⊢
        have e1 := xC_lt_xC hP (t := u) (hP.l_mem i) ha'
        exact goes_on_cI hP h hσ0 u hi' (by omega) ((xC_lt_xC hP (hP.r_mem i) hb).1 h2)
      · subst e
        have htu : t ≠ u := fun e => by subst e; exact lt_irrefl _ hu
        exact goes_on_stub hP h hσ0 htu (ha o) h1 h2

/-- If `a = p_o`, the run of `P'` begins further to the left, where the run `(c, ρ_t)` in (H3) begins in the base
copy `B_o`: `(B_o c, C_t b)` is a run of `P'` in the inserted state `(t, σ)`. -/
theorem ins_run_open (hP : P.Good) {o : P.O} (h : P.Run σ (P.p o) b) (hσ : σ ≤ P.E) {t : P.N}
    (hc : P.Run (P.tau t) c (P.rho t)) : P.step.Run (P.tC t σ) (P.xB o c) (P.xC t b) := by
  obtain ⟨hσ', ha, hb⟩ := h.bounds hP
  have hσ0 : 0 ≤ σ ∧ σ ≤ P.E := ⟨hσ'.1, hσ⟩
  obtain ⟨_, hc', _⟩ := hc.bounds hP
  have hcr := hc.lt
  have hab := h.lt
  have hpq := hP.pq o
  have hq := hP.q_mem o
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e1 := xB_lt_xC hP (o := o) (t := t) hc' hb
    omega
  · obtain ⟨i, hi, e⟩ := hc.left
    exact ⟨P.bI o i, (act_tC_bI hP hσ0 o i).2 hi, congrArg (P.xB o) e⟩
  · obtain ⟨i, hi, e⟩ := h.right
    exact ⟨P.cI t i, (act_tC_cI hP hσ0 t i).2 (Or.inl ⟨rfl, hi⟩), congrArg (P.xC t) e⟩
  · refine P.forall_I ?_ ?_
    · intro o' i hi
      rw [r_bI, l_bI]
      have hl := hP.l_mem i
      have hr := hP.r_mem i
      have hpq' := hP.pq o'
      have k := hc.apart i ((act_tC_bI hP hσ0 o' i).1 hi)
      have h2 : b ≠ P.p o' := h.ne_left hP (P.opn o')
      have e2 := xC_lt_xB hP (o := o') (t := t) hl hb
      have e4 := xC_lt_xB hP (o := o') (t := t) hr hb
      rcases eq_or_ne o' o with e | e
      · subst e
        have e1 := xB_lt_same hP (o := o') hr hc'
        have e3 := xB_lt_same hP (o := o') hl hc'
        omega
      · rcases hP.h1 o' o e with h1 | h1
        · exact Or.inl (xB_lt_of_p hP (by omega) hr hc')
        · have e3 : P.xB o c < P.xB o' (P.l i) := xB_lt_of_p hP (by omega) hc' hl
          omega
    · intro u i hi
      rw [r_cI, l_cI]
      rcases (act_tC_cI hP hσ0 u i).1 hi with ⟨e, hi'⟩ | ⟨hu, o', e⟩
      · subst e
        have k := h.apart i hi'
        have hl := hP.l_mem i
        have hr := hP.r_mem i
        have e1 := xC_lt_xB hP (o := o) (t := u) hc' hr
        have e2 := xC_lt_xC hP (t := u) hb hl
        have e3 := xC_lt_xB hP (o := o) (t := u) hc' hl
        have e4 := xC_lt_xC hP (t := u) hb hr
        omega
      · subst e
        rw [r_opn, l_opn]
        have htu : t ≠ u := fun e => by subst e; exact lt_irrefl _ hu
        have hrho : P.rho t ≠ P.rho u := fun e => htu (hP.rho_inj t u e)
        have hcu : c ≠ P.rho u := hc.ne_right hP (P.node u)
        have hpq' := hP.pq o'
        have h2 : b ≠ P.p o' := h.ne_left hP (P.opn o')
        have e1 := xC_lt_xB hP (o := o) (t := u) hc' (hP.q_mem o')
        have e2 := xC_lt_window hP (o := o') htu hb le_rfl hpq'.le
        have e3 := xC_lt_xB hP (o := o) (t := u) hc' (hP.p_mem o')
        have e4 := xC_lt_window hP (o := o') htu hb hpq'.le le_rfl
        rcases eq_or_ne o' o with e | e
        · subst e; omega
        · rcases hP.h1 o' o e with h1 | h1 <;> omega
  · refine P.forall_I ?_ ?_
    · intro o' i hi h1 h2
      rw [l_bI] at h1
      rw [r_bI] at h2 ⊢
      have hi' := (act_tC_bI hP hσ0 o' i).1 hi
      have hl := hP.l_mem i
      have hr := hP.r_mem i
      have hpq' := hP.pq o'
      rcases eq_or_ne o' o with e | e
      · subst e
        have e1 := xB_lt_same hP (o := o') hl hc'
        have e2 := xB_lt_xC hP (o := o') (t := t) hr hb
        rcases lt_trichotomy (P.r i) (P.rho t) with h3 | h3 | h3
        · obtain ⟨j, hj, j1, j2⟩ := hc.join i hi' (by omega) h3
          exact ⟨P.bI o' j, (act_tC_bI hP hσ0 o' j).2 hj, (xB_lt_same hP (hP.l_mem j) hr).2 j1,
            (xB_lt_same hP hr (hP.r_mem j)).2 j2⟩
        · obtain ⟨j, hj, j1⟩ := h.left
          have j2 := hP.lr j
          refine ⟨P.cI t j, (act_tC_cI hP hσ0 t j).2 (Or.inl ⟨rfl, hj⟩), ?_, ?_⟩
          · rw [l_cI]
            have e3 := xC_lt_xB hP (o := o') (t := t) hr (hP.l_mem j)
            omega
          · rw [r_cI]
            have e3 := xB_lt_xC hP (o := o') (t := t) hr (hP.r_mem j)
            omega
        · obtain ⟨j, hj, j1, j2⟩ := h.over_q hP (o := o') hpq'.le (by omega)
          refine ⟨P.cI t j, (act_tC_cI hP hσ0 t j).2 (Or.inl ⟨rfl, hj⟩), ?_, ?_⟩
          · rw [l_cI]
            have e3 := xC_lt_xB hP (o := o') (t := t) hr (hP.l_mem j)
            omega
          · rw [r_cI]
            have e3 := xB_lt_xC hP (o := o') (t := t) hr (hP.r_mem j)
            omega
      · rcases hP.h1 o' o e with h3 | h3
        · exfalso
          have h4 : P.xB o' (P.l i) < P.xB o c := xB_lt_of_p hP (by omega) hl hc'
          omega
        · have e1 := xC_lt_xB hP (o := o') (t := t) hl ha
          exact goes_on_bI hP h hσ0 hc (o := o') (by omega) hi' (by omega) h2
    · intro u i hi h1 h2
      rcases (act_tC_cI hP hσ0 u i).1 hi with ⟨e, hi'⟩ | ⟨hu, o', e⟩
      · subst e
        rw [l_cI] at h1
        rw [r_cI] at h2 ⊢
        have e1 := xC_lt_xB hP (o := o) (t := u) hc' (hP.l_mem i)
        exact goes_on_cI hP h hσ0 u hi' (by omega) ((xC_lt_xC hP (hP.r_mem i) hb).1 h2)
      · subst e
        rw [l_cI, l_opn] at h1
        rw [r_cI, r_opn] at h2 ⊢
        have htu : t ≠ u := fun e => by subst e; exact lt_irrefl _ hu
        have hrho : P.rho t ≠ P.rho u := fun e => htu (hP.rho_inj t u e)
        have hpq' := hP.pq o'
        have e1 := xC_lt_xB hP (o := o) (t := u) hc' (hP.p_mem o')
        rcases eq_or_ne o' o with e | e
        · subst e
          have e2 := window_lt_xC hP (o := o') htu hb hpq'.le le_rfl
          rcases lt_or_ge (P.rho u) (P.rho t) with h3 | h3
          · obtain ⟨j, hj, j1, j2⟩ := hc.cover hP (x := P.rho u) (by omega) h3
            refine ⟨P.bI o' j, (act_tC_bI hP hσ0 o' j).2 hj, ?_, ?_⟩
            · rw [l_bI]
              have e3 := xB_lt_xC hP (o := o') (t := u) (hP.l_mem j) hq
              omega
            · rw [r_bI]
              have e3 := xC_lt_xB hP (o := o') (t := u) (hP.r_mem j) hq
              omega
          · obtain ⟨j, hj, j1, j2⟩ := h.over_q hP (o := o') hpq'.le (by omega)
            refine ⟨P.cI t j, (act_tC_cI hP hσ0 t j).2 (Or.inl ⟨rfl, hj⟩), ?_, ?_⟩
            · rw [l_cI]
              have e3 := xC_lt_window hP (o := o') htu (hP.l_mem j) hpq'.le le_rfl
              omega
            · rw [r_cI]
              have e3 := window_lt_xC hP (o := o') htu (hP.r_mem j) hpq'.le le_rfl
              omega
        · rcases hP.h1 o' o e with h3 | h3
          · exfalso; omega
          · have e2 := window_lt_xC hP (o := o') htu ha le_rfl hpq'.le
            exact goes_on_stub hP h hσ0 htu (o := o') (by omega) (by omega) h2

end RectangleCovers.Plan
