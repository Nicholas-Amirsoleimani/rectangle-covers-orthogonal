module

public import RectangleCovers.DelBase

/-! # `P'` is a two-sided plan (Section 6.3) -/

@[expose] public section

noncomputable section

namespace RectangleCovers.TPlan
variable {P : TPlan} {S : Nodes}

/-! ## (E1): the windows of `P'` are pairwise disjoint -/

/-- Two intervals of words are disjoint if the words of the first one begin with `(a, b, c)`, those of the second
one with `(a', b', c')`, and these beginnings are different. -/
theorem pos_apart {a b c w1 w2 a' b' c' w1' w2' : ℤ} (hb : P.Dig b) (hc : P.Dig c) (h1 : P.Dig w1) (h2 : P.Dig w2)
    (hb' : P.Dig b') (hc' : P.Dig c') (h1' : P.Dig w1') (h2' : P.Dig w2') (h : ¬ (a = a' ∧ b = b' ∧ c = c')) :
    P.pos a b c w2 < P.pos a' b' c' w1' ∨ P.pos a' b' c' w2' < P.pos a b c w1 := by
  rw [pos_lt hb hc h2 hb' hc' h1', pos_lt hb' hc' h2' hb hc h1]
  omega

/-- The sides `x` and `y` are words that begin with `(a, b, c)`. -/
structure WinAt (P : TPlan) (a b c x y : ℤ) : Prop where
  hb : P.Dig b
  hc : P.Dig c
  words : ∃ w1 w2, P.Dig w1 ∧ P.Dig w2 ∧ x = P.pos a b c w1 ∧ y = P.pos a b c w2

/-- Windows with different beginnings are disjoint. -/
theorem WinAt.apart {a b c x y a' b' c' x' y' : ℤ} (h : P.WinAt a b c x y) (h' : P.WinAt a' b' c' x' y')
    (hn : ¬ (a = a' ∧ b = b' ∧ c = c')) : y < x' ∨ y' < x := by
  obtain ⟨w1, w2, k1, k2, e1, e2⟩ := h.words
  obtain ⟨w1', w2', k1', k2', e1', e2'⟩ := h'.words
  rw [e1, e2, e1', e2']
  exact pos_apart h.hb h.hc k1 k2 h'.hb h'.hc k1' k2' hn

/-- the window of an early rectangle in a copy `C_(t,i)` -/
theorem win_C_ear (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (i o : P.O) :
    P.WinAt (P.pE i) (P.gap P.qL (P.pE o)) (S.rho t) (P.xK S (Sum.inr (Sum.inl (t, i))) (P.pE o))
      (P.xK S (Sum.inr (Sum.inl (t, i))) (P.qE o)) := by
  have h0 := hP.pqE o
  obtain ⟨e1, e2⟩ := sC_ear hP o le_rfl h0.le
  obtain ⟨e3, e4⟩ := sC_ear hP o h0.le le_rfl
  have m1 := sC_mem hP (lx (hP.pE_mem o))
  rw [e1] at m1
  refine ⟨dM hP m1.1, dl hP (rho_mem hP hS t), P.pE o, P.qE o, dl hP (hP.pE_mem o), dl hP (hP.qE_mem o), ?_, ?_⟩
  · show P.pos (P.pE i) (P.sC (P.pE o)).1 (S.rho t) (P.sC (P.pE o)).2 = _
    rw [e1, e2]
  · show P.pos (P.pE i) (P.sC (P.qE o)).1 (S.rho t) (P.sC (P.qE o)).2 = _
    rw [e3, e4]

/-- the window of a late rectangle in a copy `C_(t,i)` -/
theorem win_C_lat (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (i o : P.O) :
    P.WinAt (P.pE i) (P.pL o) (S.rho t) (P.xK S (Sum.inr (Sum.inl (t, i))) (P.pL o))
      (P.xK S (Sum.inr (Sum.inl (t, i))) (P.qL o)) := by
  have m1 := sC_mem hP (lx (hP.pL_mem o))
  have m2 := sC_mem hP (lx (hP.qL_mem o))
  refine ⟨dl hP (hP.pL_mem o), dl hP (rho_mem hP hS t), (P.sC (P.pL o)).2, (P.sC (P.qL o)).2, dM2 m1.2, dM2 m2.2, ?_, ?_⟩
  · show P.pos (P.pE i) (P.sC (P.pL o)).1 (S.rho t) (P.sC (P.pL o)).2 = _
    rw [(sC_pL hP o).1]
  · show P.pos (P.pE i) (P.sC (P.qL o)).1 (S.rho t) (P.sC (P.qL o)).2 = _
    rw [(sC_qL hP o).1]

/-- the window of an early rectangle in a copy `D_(t,j)` -/
theorem win_D_ear (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (j o : P.O) :
    P.WinAt (P.pE o) (P.pL j) (S.c t) (P.xK S (Sum.inr (Sum.inr (t, j))) (P.pE o))
      (P.xK S (Sum.inr (Sum.inr (t, j))) (P.qE o)) := by
  have m1 := sD_mem hP (lx (hP.pE_mem o))
  have m2 := sD_mem hP (lx (hP.qE_mem o))
  refine ⟨dl hP (hP.pL_mem j), dl hP (c_mem hP hS t), (P.sD (P.pE o)).2, (P.sD (P.qE o)).2, dM2 m1.2, dM2 m2.2, ?_, ?_⟩
  · show P.pos (P.sD (P.pE o)).1 (P.pL j) (S.c t) (P.sD (P.pE o)).2 = _
    rw [(sD_pE hP o).1]
  · show P.pos (P.sD (P.qE o)).1 (P.pL j) (S.c t) (P.sD (P.qE o)).2 = _
    rw [(sD_qE hP o).1]

/-- the window of a late rectangle in a copy `D_(t,j)` -/
theorem win_D_lat (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (j o : P.O) :
    P.WinAt (P.gap P.qE (P.pL o)) (P.pL j) (S.c t) (P.xK S (Sum.inr (Sum.inr (t, j))) (P.pL o))
      (P.xK S (Sum.inr (Sum.inr (t, j))) (P.qL o)) := by
  have h0 := hP.pqL o
  obtain ⟨e1, e2⟩ := sD_lat hP o le_rfl h0.le
  obtain ⟨e3, e4⟩ := sD_lat hP o h0.le le_rfl
  refine ⟨dl hP (hP.pL_mem j), dl hP (c_mem hP hS t), P.pL o, P.qL o, dl hP (hP.pL_mem o), dl hP (hP.qL_mem o), ?_, ?_⟩
  · show P.pos (P.sD (P.pL o)).1 (P.pL j) (S.c t) (P.sD (P.pL o)).2 = _
    rw [e1, e2]
  · show P.pos (P.sD (P.qL o)).1 (P.pL j) (S.c t) (P.sD (P.qL o)).2 = _
    rw [e3, e4]

/-- (E1) for two early rectangles of `P'` -/
theorem step_wee (hP : P.Good) (hS : P.NodesGood S) (κ κ' : P.Ins S) (o o' : P.O) (h : ¬ (κ = κ' ∧ o = o')) :
    P.xK S (Sum.inr κ) (P.qE o) < P.xK S (Sum.inr κ') (P.pE o') ∨
      P.xK S (Sum.inr κ') (P.qE o') < P.xK S (Sum.inr κ) (P.pE o) := by
  by_cases e : κ = κ'
  · subst e
    have h1 := hP.wee o o' fun e => h ⟨rfl, e⟩
    rw [xK_lt hP hS _ (lx (hP.qE_mem o)) (lx (hP.pE_mem o')), xK_lt hP hS _ (lx (hP.qE_mem o')) (lx (hP.pE_mem o))]
    exact h1
  · rcases κ with ⟨t, i⟩ | ⟨t, j⟩ <;> rcases κ' with ⟨t', i'⟩ | ⟨t', j'⟩
    · refine (win_C_ear hP hS t i o).apart (win_C_ear hP hS t' i' o') fun k => e ?_
      rw [pE_inj hP k.1, hS.rho_inj t t' k.2.2]
    · exact (win_C_ear hP hS t i o).apart (win_D_ear hP hS t' j' o') fun k => c_ne_rho hP hS t' t k.2.2.symm
    · exact (win_D_ear hP hS t j o).apart (win_C_ear hP hS t' i' o') fun k => c_ne_rho hP hS t t' k.2.2
    · refine (win_D_ear hP hS t j o).apart (win_D_ear hP hS t' j' o') fun k => e ?_
      rw [pL_inj hP k.2.1, hS.c_inj t t' k.2.2]

/-- (E1) for two late rectangles of `P'` -/
theorem step_wll (hP : P.Good) (hS : P.NodesGood S) (κ κ' : P.Ins S) (o o' : P.O) (h : ¬ (κ = κ' ∧ o = o')) :
    P.xK S (Sum.inr κ) (P.qL o) < P.xK S (Sum.inr κ') (P.pL o') ∨
      P.xK S (Sum.inr κ') (P.qL o') < P.xK S (Sum.inr κ) (P.pL o) := by
  by_cases e : κ = κ'
  · subst e
    have h1 := hP.wll o o' fun e => h ⟨rfl, e⟩
    rw [xK_lt hP hS _ (lx (hP.qL_mem o)) (lx (hP.pL_mem o')), xK_lt hP hS _ (lx (hP.qL_mem o')) (lx (hP.pL_mem o))]
    exact h1
  · rcases κ with ⟨t, i⟩ | ⟨t, j⟩ <;> rcases κ' with ⟨t', i'⟩ | ⟨t', j'⟩
    · refine (win_C_lat hP hS t i o).apart (win_C_lat hP hS t' i' o') fun k => e ?_
      rw [pE_inj hP k.1, hS.rho_inj t t' k.2.2]
    · exact (win_C_lat hP hS t i o).apart (win_D_lat hP hS t' j' o') fun k => c_ne_rho hP hS t' t k.2.2.symm
    · exact (win_D_lat hP hS t j o).apart (win_C_lat hP hS t' i' o') fun k => c_ne_rho hP hS t t' k.2.2
    · refine (win_D_lat hP hS t j o).apart (win_D_lat hP hS t' j' o') fun k => e ?_
      rw [pL_inj hP k.2.1, hS.c_inj t t' k.2.2]

/-- (E1) for an early and a late rectangle of `P'` -/
theorem step_wel (hP : P.Good) (hS : P.NodesGood S) (κ κ' : P.Ins S) (o o' : P.O) :
    P.xK S (Sum.inr κ) (P.qE o) < P.xK S (Sum.inr κ') (P.pL o') ∨
      P.xK S (Sum.inr κ') (P.qL o') < P.xK S (Sum.inr κ) (P.pE o) := by
  rcases κ with ⟨t, i⟩ | ⟨t, j⟩ <;> rcases κ' with ⟨t', i'⟩ | ⟨t', j'⟩
  · exact (win_C_ear hP hS t i o).apart (win_C_lat hP hS t' i' o') fun k => gapL_ne hP _ _ k.2.1
  · exact (win_C_ear hP hS t i o).apart (win_D_lat hP hS t' j' o') fun k => c_ne_rho hP hS t' t k.2.2.symm
  · exact (win_D_ear hP hS t j o).apart (win_C_lat hP hS t' i' o') fun k => c_ne_rho hP hS t t' k.2.2
  · exact (win_D_ear hP hS t j o).apart (win_D_lat hP hS t' j' o') fun k => gapE_ne hP _ _ k.1.symm

/-! ## The copies are connected with each other (Section 6.8) -/

theorem Meet.symm {i j : P.I} (h : P.Meet i j) : P.Meet j i := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem meet_path_symm {i j : P.I} (h : Relation.ReflTransGen P.Meet i j) : Relation.ReflTransGen P.Meet j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.head h2.symm ih

/-- Rectangles that meet in `P` also meet in every copy. -/
theorem meet_copy (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {u v : P.I} (h : P.Meet u v) :
    (P.step S).Meet (P.nI S k u) (P.nI S k v) := by
  have s1 := s_mem hP u
  have s2 := s_mem hP v
  have e1 := e_mem hP u
  have e2 := e_mem hP v
  exact ⟨(xK_lt hP hS k (lx (hP.l_mem u)) (lx (hP.r_mem v))).2 h.1, (xK_lt hP hS k (lx (hP.l_mem v)) (lx (hP.r_mem u))).2 h.2.1,
    tK_lt hP hS k s1.1 h.2.2.1 e2.2, tK_lt hP hS k s2.1 h.2.2.2 e1.2⟩

/-- Every rectangle of the copy `k` and every rectangle of the copy `k'` are joined by a chain of rectangles that
meet. -/
def Joined (P : TPlan) (S : Nodes) (k k' : P.Copy S) : Prop :=
  ∀ u v, Relation.ReflTransGen (P.step S).Meet (P.nI S k u) (P.nI S k' v)

/-- It is enough that one rectangle of `k` and one rectangle of `k'` meet. -/
theorem Joined.of_meet (hP : P.Good) (hS : P.NodesGood S) {k k' : P.Copy S} {u v : P.I}
    (h : (P.step S).Meet (P.nI S k u) (P.nI S k' v)) : P.Joined S k k' := by
  have inside : ∀ k u v, Relation.ReflTransGen (P.step S).Meet (P.nI S k u) (P.nI S k v) := fun k u v =>
    Relation.ReflTransGen.lift (P.nI S k) (fun _ _ h => meet_copy hP hS k h) _ _ (hP.conn u v)
  exact fun u' v' => ((inside k u' u).tail h).trans (inside k' v v')

theorem Joined.symm {k k' : P.Copy S} (h : P.Joined S k k') : P.Joined S k' k := fun u v => meet_path_symm (h v u)
theorem Joined.trans (hP : P.Good) {k k' k'' : P.Copy S} (h : P.Joined S k k') (h' : P.Joined S k' k'') :
    P.Joined S k k'' := by
  obtain ⟨o⟩ := hP.neO
  exact fun u v => (h u (P.ear o)).trans (h' (P.ear o) v)

theorem tK_zero (κ : P.Ins S) : P.tK S (Sum.inr κ) 0 = 0 := ite_eq_left le_rfl
theorem tK_T (hP : P.Good) (κ : P.Ins S) : P.tK S (Sum.inr κ) P.T = P.T' S := by
  have hT := T_pos hP
  have h := tK_ins κ (y := P.T) (by omega)
  omega

/-- The rectangle of `B_(i,j)` with the right side `ρ_t` that is active in state `τ_t` meets the right stub in
`C_(t,i)`. -/
theorem joined_BC (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (i j : P.O) :
    P.Joined S (Sum.inl (i, j)) (Sum.inr (Sum.inl (t, i))) := by
  obtain ⟨v, hv, e⟩ := hS.rho_side t
  have hv' : P.s v ≤ S.tau t ∧ S.tau t < P.e v := hv
  refine Joined.of_meet hP hS (u := v) (v := P.lat j) ⟨?_, ?_, ?_, ?_⟩
  · show P.xK S (Sum.inl (i, j)) (P.l v) < P.xK S (Sum.inr (Sum.inl (t, i))) (P.qL j)
    have h1 := hP.lr v
    have h2 := hP.pL_mem j
    have h3 := hP.qL_mem j
    have hM := hP.M_pos
    rw [stubR hP, xB, pos_lt (dl hP (hP.pL_mem j)) (dl hP (hP.l_mem v)) (dig (by omega)) (dl hP (hP.pL_mem j))
      (dl hP (rho_mem hP hS t)) (dig (by omega))]
    omega
  · show P.xK S (Sum.inr (Sum.inl (t, i))) (P.pL j) < P.xK S (Sum.inl (i, j)) (P.r v)
    have hM := hP.M_pos
    have e1 : P.xK S (Sum.inr (Sum.inl (t, i))) (P.pL j) = P.pos (P.pE i) (P.pL j) (S.rho t) (-1) := by
      show P.pos (P.pE i) (P.sC (P.pL j)).1 (S.rho t) (P.sC (P.pL j)).2 = _
      rw [(sC_pL hP j).1, (sC_pL hP j).2]
    rw [e1, xB, e, pos_lt (dl hP (hP.pL_mem j)) (dl hP (rho_mem hP hS t)) (dig (by omega)) (dl hP (hP.pL_mem j))
      (dl hP (rho_mem hP hS t)) (dig (by omega))]
    omega
  · show P.tK S (Sum.inl (i, j)) (P.s v) < P.tK S (Sum.inr (Sum.inl (t, i))) (P.e (P.lat j))
    have h1 := s_mem hP v
    have h2 := e_mem hP v
    have h3 := tK_lt hP hS (Sum.inl (i, j)) h1.1 (hP.se v) h2.2
    have h4 := tK_mem hP hS (Sum.inl (i, j)) (y := P.e v) (by omega)
    rw [hP.e_lat j, tK_T hP]
    omega
  · show P.tK S (Sum.inr (Sum.inl (t, i))) (P.s (P.lat j)) < P.tK S (Sum.inl (i, j)) (P.e v)
    have h1 := s_mem hP (P.lat j)
    have h2 := e_mem hP v
    have h3 := tK_ins (S := S) (Sum.inl (t, i)) (y := P.s (P.lat j)) (by omega)
    have h4 := (after_event hP (Sum.inl (t, i) : P.Ins S) (P.e v)).1 hv'.2
    have h5 := beta_mem hP hS (Sum.inl (t, i))
    have hT := T_pos hP
    rw [tK_base]
    omega

/-- The rectangle of `B_(i,j)` with the left side `c_t` that is active in state `τ_t` meets the left stub in
`D_(t,j)`. -/
theorem joined_BD (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (i j : P.O) :
    P.Joined S (Sum.inl (i, j)) (Sum.inr (Sum.inr (t, j))) := by
  obtain ⟨v, hv, e⟩ := hS.c_side t
  have hv' : P.s v ≤ S.tau t ∧ S.tau t < P.e v := hv
  refine Joined.of_meet hP hS (u := v) (v := P.ear i) ⟨?_, ?_, ?_, ?_⟩
  · show P.xK S (Sum.inl (i, j)) (P.l v) < P.xK S (Sum.inr (Sum.inr (t, j))) (P.qE i)
    have hM := hP.M_pos
    have e1 : P.xK S (Sum.inr (Sum.inr (t, j))) (P.qE i) = P.pos (P.pE i) (P.pL j) (S.c t) 1 := by
      show P.pos (P.sD (P.qE i)).1 (P.pL j) (S.c t) (P.sD (P.qE i)).2 = _
      rw [(sD_qE hP i).1, (sD_qE hP i).2]
    rw [e1, xB, e, pos_lt (dl hP (hP.pL_mem j)) (dl hP (c_mem hP hS t)) (dig (by omega)) (dl hP (hP.pL_mem j))
      (dl hP (c_mem hP hS t)) (dig (by omega))]
    omega
  · show P.xK S (Sum.inr (Sum.inr (t, j))) (P.pE i) < P.xK S (Sum.inl (i, j)) (P.r v)
    have h1 := hP.lr v
    have h2 := hP.pE_mem i
    have h3 := hP.qE_mem i
    have hM := hP.M_pos
    rw [stubL hP, xB, pos_lt (dl hP (hP.pL_mem j)) (dl hP (c_mem hP hS t)) (dig (by omega)) (dl hP (hP.pL_mem j))
      (dl hP (hP.r_mem v)) (dig (by omega))]
    omega
  · show P.tK S (Sum.inl (i, j)) (P.s v) < P.tK S (Sum.inr (Sum.inr (t, j))) (P.e (P.ear i))
    have h1 := e_mem hP (P.ear i)
    have h3 := tK_ins (S := S) (Sum.inr (t, j)) (y := P.e (P.ear i)) (by omega)
    have h4 := (after_event hP (Sum.inr (t, j) : P.Ins S) (P.s v)).2 hv'.1
    have h5 := beta_mem hP hS (Sum.inr (t, j))
    have hT := T_pos hP
    rw [tK_base]
    omega
  · show P.tK S (Sum.inr (Sum.inr (t, j))) (P.s (P.ear i)) < P.tK S (Sum.inl (i, j)) (P.e v)
    have h2 := e_mem hP v
    have hW := W_pos (S := S) hP
    have h3 := mulW (S := S) hP (show 1 ≤ P.e v + 1 by omega)
    rw [one_mul] at h3
    rw [hP.s_ear i, tK_zero, tK_base]
    omega

/-- So all copies are connected with each other. -/
theorem joined_all (hP : P.Good) (hS : P.NodesGood S) (k k' : P.Copy S) : P.Joined S k k' := by
  obtain ⟨o⟩ := hP.neO
  obtain ⟨t0⟩ := hS.neN
  have base : ∀ i j, P.Joined S (Sum.inl (i, j)) (Sum.inl (o, o)) := by
    intro i j
    have h1 := joined_BC hP hS t0 i j
    have h2 := (joined_BC hP hS t0 i o).symm
    have h3 := joined_BD hP hS t0 i o
    have h4 := (joined_BD hP hS t0 o o).symm
    exact Joined.trans hP (Joined.trans hP h1 h2) (Joined.trans hP h3 h4)
  have all : ∀ k, P.Joined S k (Sum.inl (o, o)) := by
    rintro (⟨i, j⟩ | ⟨t, i⟩ | ⟨t, j⟩)
    · exact base i j
    · exact Joined.trans hP (joined_BC hP hS t i o).symm (base i o)
    · exact Joined.trans hP (joined_BD hP hS t o j).symm (base o j)
  exact Joined.trans hP (all k) (all k').symm

/-! ## The result -/

/-- **If `P` is a two-sided plan, then so is `P'`.** -/
theorem Good.step (hP : P.Good) (hS : P.NodesGood S) : (P.step S).Good where
  lr := fun x => (xK_lt hP hS x.1 (lx (hP.l_mem x.2)) (lx (hP.r_mem x.2))).2 (hP.lr x.2)
  se := fun x => tK_lt hP hS x.1 (s_mem hP x.2).1 (hP.se x.2) (e_mem hP x.2).2
  Ml := fun x => (xK_mem hP hS x.1 (lx (hP.l_mem x.2))).1
  rM := fun x => (xK_mem hP hS x.1 (lx (hP.r_mem x.2))).2
  s0 := fun x => (tK_mem hP hS x.1 (y := P.s x.2) ⟨(s_mem hP x.2).1, (s_mem hP x.2).2.le⟩).1
  eT := fun x => (tK_mem hP hS x.1 (y := P.e x.2) ⟨(e_mem hP x.2).1.le, (e_mem hP x.2).2⟩).2
  sides := fun x y h => hP.sides x.2 y.2 (xK_inj hP hS (hP.l_mem x.2) (hP.r_mem y.2) h).2
  events := fun x y h => hP.events x.2 y.2 (tK_inj hP hS ⟨(s_mem hP x.2).1, (s_mem hP x.2).2.le⟩
    ⟨(e_mem hP y.2).1.le, (e_mem hP y.2).2⟩ h)
  s_ear := fun o => by
    show P.tK S (Sum.inr o.1) (P.s (P.ear o.2)) = 0
    rw [hP.s_ear o.2, tK_zero]
  ear_of := by
    rintro ⟨k, u⟩ h
    obtain ⟨h1, κ, h2⟩ := (tK_ends hP hS k (y := P.s u) ⟨(s_mem hP u).1, (s_mem hP u).2.le⟩).1 h
    obtain ⟨o, h3⟩ := hP.ear_of u h1
    refine ⟨(κ, o), ?_⟩
    show ((Sum.inr κ, P.ear o) : P.Copy S × P.I) = (k, u)
    rw [h2, h3]
  e_lat := fun o => by
    show P.tK S (Sum.inr o.1) (P.e (P.lat o.2)) = P.T' S
    rw [hP.e_lat o.2, tK_T hP]
  lat_of := by
    rintro ⟨k, u⟩ h
    obtain ⟨h1, κ, h2⟩ := (tK_ends hP hS k (y := P.e u) ⟨(e_mem hP u).1.le, (e_mem hP u).2⟩).2 h
    obtain ⟨o, h3⟩ := hP.lat_of u h1
    refine ⟨(κ, o), ?_⟩
    show ((Sum.inr κ, P.lat o) : P.Copy S × P.I) = (k, u)
    rw [h2, h3]
  wee := by
    rintro ⟨κ, o⟩ ⟨κ', o'⟩ h
    exact step_wee hP hS κ κ' o o' fun e => h (by rw [e.1, e.2])
  wll := by
    rintro ⟨κ, o⟩ ⟨κ', o'⟩ h
    exact step_wll hP hS κ κ' o o' fun e => h (by rw [e.1, e.2])
  wel := by
    rintro ⟨κ, o⟩ ⟨κ', o'⟩
    exact step_wel hP hS κ κ' o o'
  conn := by
    rintro ⟨k, u⟩ ⟨k', v⟩
    exact joined_all hP hS k k' u v
  neO := by
    obtain ⟨o⟩ := hP.neO
    obtain ⟨t⟩ := hS.neN
    exact ⟨((Sum.inl (t, o), o) : P.Ins S × P.O)⟩

end RectangleCovers.TPlan
