module

public import RectangleCovers.DelRun

/-! # Private cells of `P'` in the base copies (Section 6.5)

The pairs (1) and (2) of Proposition 6.6, and its last sentence. The base copy `B_(i,j)` lies in the block of the
words that begin with `pE i` and `pL j`. `cover_any` says which rectangles can contain a column of this block at
any moment, and `cover_clean` says it for clean moments. These two lists take the place of Lemma 6.10. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.TPlan
variable {P : TPlan} {S : Nodes}

/-- An active rectangle covers its columns. -/
theorem rect_full (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {u : P.I} {s : ℤ} (hs : 0 ≤ s ∧ s < P.T' S)
    (hu : P.Act (P.st S k s) u) : Full (P.step S).region s (P.xK S k (P.l u)) (P.xK S k (P.r u)) :=
  fun _ z1 z2 => (mem_step hP hS).2 ⟨hs, k, u, hu, z1, z2⟩

/-- What can cover a column of the block of `B_(i,j)`:
* a rectangle of `B_(i,j)`;
* if the third digit is `ρ_t`: a rectangle of `C_(t,i)` that lies between the copies of the sides `pL j` and
  `qL j`;
* if the third digit is `c_t`: a rectangle of `D_(t,j)` that lies between the copies of the sides `pE i` and
  `qE i`;
* a rectangle that goes on to the first or to the last column of the block (`φ_K(z)` with `z = -M` or `z = M`). -/
theorem cover_any (hP : P.Good) (hS : P.NodesGood S) {i j : P.O} {d3 w s : ℤ} (h3 : -P.M < d3 ∧ d3 < P.M) (hw : P.Dig w)
    (h : (P.pos (P.pE i) (P.pL j) d3 w, s) ∈ (P.step S).region) :
    (∃ u, P.Act (P.st S (Sum.inl (i, j)) s) u ∧ (P.l u < d3 ∨ (P.l u = d3 ∧ 0 ≤ w)) ∧
      (d3 < P.r u ∨ (P.r u = d3 ∧ w < 0))) ∨
    (∃ t u, d3 = S.rho t ∧ P.Act (P.st S (Sum.inr (Sum.inl (t, i))) s) u ∧ (P.pL j ≤ P.l u ∧ P.r u ≤ P.qL j) ∧
      (-1 ≤ w ∧ w < P.qL j - P.pL j)) ∨
    (∃ t u, d3 = S.c t ∧ P.Act (P.st S (Sum.inr (Sum.inr (t, j))) s) u ∧ (P.pE i ≤ P.l u ∧ P.r u ≤ P.qE i) ∧
      (P.pE i - P.qE i ≤ w ∧ w < 1)) ∨
    (∃ α β z, Full (P.step S).region s α β ∧ (α ≤ P.pos (P.pE i) (P.pL j) d3 w ∧ P.pos (P.pE i) (P.pL j) d3 w < β) ∧
      (z = -P.M ∨ z = P.M) ∧ α ≤ P.phi S (Sum.inl (i, j)) z ∧ P.phi S (Sum.inl (i, j)) z < β) := by
  have hM := hP.M_pos
  have dj := dl hP (hP.pL_mem j)
  have d0 := dl hP h3
  have dlo : P.Dig (-P.M) := dig (by omega)
  have dhi : P.Dig P.M := dig (by omega)
  have dw : P.Dig (2 * P.M + 1) := dig (by omega)
  obtain ⟨hs, k, u, h1, k2, k3⟩ := (mem_step hP hS).1 h
  have full := rect_full hP hS k hs h1
  have hu := hP.lr u
  have elo : P.phi S (Sum.inl (i, j)) (-P.M) = P.pos (P.pE i) (P.pL j) (-P.M) (2 * P.M + 1) := rfl
  have ehi : P.phi S (Sum.inl (i, j)) P.M = P.pos (P.pE i) (P.pL j) P.M (2 * P.M + 1) := rfl
  rcases k with ⟨i', j'⟩ | ⟨t, i'⟩ | ⟨t, j'⟩
  · obtain ⟨e1, e2, h4⟩ := in_B hP (lx (hP.l_mem u)) (lx (hP.r_mem u)) dj d0 hw k2 k3
    have e3 := pE_inj hP e1
    have e4 := pL_inj hP e2
    subst e3 e4
    exact Or.inl ⟨u, h1, by omega⟩
  · have dt := dl hP (rho_mem hP hS t)
    have lt := rho_mem hP hS t
    have m1 := sC_mem hP (lx (hP.l_mem u))
    have m2 := sC_mem hP (lx (hP.r_mem u))
    have a1 : P.xK S (Sum.inr (Sum.inl (t, i'))) (P.l u) =
      P.pos (P.pE i') (P.sC (P.l u)).1 (S.rho t) (P.sC (P.l u)).2 := rfl
    have a2 : P.xK S (Sum.inr (Sum.inl (t, i'))) (P.r u) =
      P.pos (P.pE i') (P.sC (P.r u)).1 (S.rho t) (P.sC (P.r u)).2 := rfl
    have b1 := k2
    have b2 := k3
    rw [a1, pos_le (dM hP m1.1) dt (dM2 m1.2) dj d0 hw] at b1
    rw [a2, pos_lt dj d0 hw (dM hP m2.1) dt (dM2 m2.2)] at b2
    have e1 : P.pE i = P.pE i' := by omega
    have e2 := pE_inj hP e1
    subst e2
    rcases lt_or_ge (P.sC (P.l u)).1 (P.pL j) with c1 | c1
    · refine Or.inr (Or.inr (Or.inr ⟨_, _, -P.M, full, ⟨k2, k3⟩, Or.inl rfl, ?_, ?_⟩))
      · rw [elo, a1, pos_le (dM hP m1.1) dt (dM2 m1.2) dj dlo dw]
        omega
      · rw [elo, a2, pos_lt dj dlo dw (dM hP m2.1) dt (dM2 m2.2)]
        omega
    · rcases lt_or_ge (P.pL j) (P.sC (P.r u)).1 with c2 | c2
      · refine Or.inr (Or.inr (Or.inr ⟨_, _, P.M, full, ⟨k2, k3⟩, Or.inr rfl, ?_, ?_⟩))
        · rw [ehi, a1, pos_le (dM hP m1.1) dt (dM2 m1.2) dj dhi dw]
          omega
        · rw [ehi, a2, pos_lt dj dhi dw (dM hP m2.1) dt (dM2 m2.2)]
          omega
      · rcases sC_cases (P := P) (P.l u) with ⟨o, f1, f2, f3⟩ | ⟨_, f2, _⟩
        · have e3 : P.pL o = P.pL j := by omega
          have e4 := pL_inj hP e3
          subst e4
          rcases sC_cases (P := P) (P.r u) with ⟨o', g1, g2, g3⟩ | ⟨_, g2, _⟩
          · have e5 : P.pL o' = P.pL o := by omega
            have e6 := pL_inj hP e5
            subst e6
            exact Or.inr (Or.inl ⟨t, u, by omega, h1, by omega, by omega⟩)
          · exact absurd (show P.gap P.qL (P.r u) = P.pL o by omega) (gapL_ne hP _ _)
        · exact absurd (show P.gap P.qL (P.l u) = P.pL j by omega) (gapL_ne hP _ _)
  · have dt := dl hP (c_mem hP hS t)
    have lt := c_mem hP hS t
    have dj' := dl hP (hP.pL_mem j')
    have m1 := sD_mem hP (lx (hP.l_mem u))
    have m2 := sD_mem hP (lx (hP.r_mem u))
    have a1 : P.xK S (Sum.inr (Sum.inr (t, j'))) (P.l u) =
      P.pos (P.sD (P.l u)).1 (P.pL j') (S.c t) (P.sD (P.l u)).2 := rfl
    have a2 : P.xK S (Sum.inr (Sum.inr (t, j'))) (P.r u) =
      P.pos (P.sD (P.r u)).1 (P.pL j') (S.c t) (P.sD (P.r u)).2 := rfl
    have b1 := k2
    have b2 := k3
    rw [a1, pos_le dj' dt (dM2 m1.2) dj d0 hw] at b1
    rw [a2, pos_lt dj d0 hw dj' dt (dM2 m2.2)] at b2
    rcases lt_or_ge (P.sD (P.l u)).1 (P.pE i) with c1 | c1
    · refine Or.inr (Or.inr (Or.inr ⟨_, _, -P.M, full, ⟨k2, k3⟩, Or.inl rfl, ?_, ?_⟩))
      · rw [elo, a1, pos_le dj' dt (dM2 m1.2) dj dlo dw]
        omega
      · rw [elo, a2, pos_lt dj dlo dw dj' dt (dM2 m2.2)]
        omega
    · rcases lt_or_ge (P.pE i) (P.sD (P.r u)).1 with c2 | c2
      · refine Or.inr (Or.inr (Or.inr ⟨_, _, P.M, full, ⟨k2, k3⟩, Or.inr rfl, ?_, ?_⟩))
        · rw [ehi, a1, pos_le dj' dt (dM2 m1.2) dj dhi dw]
          omega
        · rw [ehi, a2, pos_lt dj dhi dw dj' dt (dM2 m2.2)]
          omega
      · have e1 : P.pL j = P.pL j' := by omega
        have e2 := pL_inj hP e1
        subst e2
        rcases sD_cases (P := P) (P.l u) with ⟨o, f1, f2, f3⟩ | ⟨_, f2, _⟩
        · have e3 : P.pE o = P.pE i := by omega
          have e4 := pE_inj hP e3
          subst e4
          rcases sD_cases (P := P) (P.r u) with ⟨o', g1, g2, g3⟩ | ⟨_, g2, _⟩
          · have e5 : P.pE o' = P.pE o := by omega
            have e6 := pE_inj hP e5
            subst e6
            exact Or.inr (Or.inr (Or.inl ⟨t, u, by omega, h1, by omega, by omega⟩))
          · exact absurd (show P.gap P.qE (P.r u) = P.pE o by omega) (gapE_ne hP _ _)
        · exact absurd (show P.gap P.qE (P.l u) = P.pE i by omega) (gapE_ne hP _ _)

/-- No late window contains an early one. -/
theorem win_CE (hP : P.Good) {o j : P.O} (h : P.pL j ≤ P.pE o ∧ P.qE o ≤ P.qL j) : False := by
  have h1 := hP.wel o j
  have h2 := hP.pqE o
  have h3 := hP.pqL j
  omega
/-- No early window contains a late one. -/
theorem win_DL (hP : P.Good) {o i : P.O} (h : P.pE i ≤ P.pL o ∧ P.qL o ≤ P.qE i) : False := by
  have h1 := hP.wel i o
  have h2 := hP.pqL o
  have h3 := hP.pqE i
  omega

/-- At a clean moment, the first and the last column of a block are not covered. -/
theorem ends_free (hP : P.Good) (hS : P.NodesGood S) {i j : P.O} {z s : ℤ} (hs : P.Clean S s)
    (hz : z = -P.M ∨ z = P.M) : (P.phi S (Sum.inl (i, j)) z, s) ∉ (P.step S).region := by
  intro h
  have hM := hP.M_pos
  have h1 := cell_mem hP (base_free hP hS hs (by omega) h)
  omega

/-- What can cover a column of the block of `B_(i,j)` at a clean moment: a rectangle of `B_(i,j)`; the right stub
of `t`, that is, the copy of the late rectangle `j` in `C_(t,i)`, if this copy has run; the left stub of `t`, that
is, the copy of the early rectangle `i` in `D_(t,j)`, as long as this copy has not run. -/
theorem cover_clean (hP : P.Good) (hS : P.NodesGood S) {i j : P.O} {d3 w s : ℤ} (hs : P.Clean S s)
    (h3 : -P.M < d3 ∧ d3 < P.M) (hw : P.Dig w) (h : (P.pos (P.pE i) (P.pL j) d3 w, s) ∈ (P.step S).region) :
    (∃ u, P.Act (P.st S (Sum.inl (i, j)) s) u ∧ (P.l u < d3 ∨ (P.l u = d3 ∧ 0 ≤ w)) ∧
      (d3 < P.r u ∨ (P.r u = d3 ∧ w < 0))) ∨
    (∃ t, d3 = S.rho t ∧ P.beta S (Sum.inl (t, i)) + P.T ≤ s + 1 ∧ (-1 ≤ w ∧ w < P.qL j - P.pL j)) ∨
    (∃ t, d3 = S.c t ∧ s ≤ P.beta S (Sum.inr (t, j)) ∧ (P.pE i - P.qE i ≤ w ∧ w < 1)) := by
  rcases cover_any hP hS h3 hw h with h1 | ⟨t, u, h1, h2, h4, h5⟩ | ⟨t, u, h1, h2, h4, h5⟩ | ⟨α, β, z, h1, _, h4, h5, h6⟩
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨t, h1, ?_, h5⟩)
    rcases hs (Sum.inl (t, i)) with h6 | h6
    · rw [st_early hP h6] at h2
      obtain ⟨o, rfl⟩ := act_first hP h2
      exact (win_CE hP h4).elim
    · exact h6
  · refine Or.inr (Or.inr ⟨t, h1, ?_, h5⟩)
    rcases hs (Sum.inr (t, j)) with h6 | h6
    · exact h6
    · rw [st_late hP h6] at h2
      obtain ⟨o, rfl⟩ := act_last hP h2
      exact (win_DL hP h4).elim
  · exact (ends_free hP hS hs h4 (h1 _ h5 h6)).elim

/-- A two-sided plan has at least two states. -/
theorem T_two (hP : P.Good) : 2 ≤ P.T := by
  obtain ⟨o⟩ := hP.neO
  have h1 := hP.e_lat o
  have h2 := hP.se (P.lat o)
  have h3 := hP.s0 (P.lat o)
  by_contra h4
  obtain ⟨o', e⟩ := hP.ear_of (P.lat o) (by omega)
  have h5 : P.pE o' = P.pL o := congrArg P.l e
  have h6 : P.qE o' = P.qL o := congrArg P.r e
  exact win_CE hP (o := o') (j := o) (by omega)

/-- the side `y` of `B_(i,j)` as a word -/
theorem xB (i j : P.O) (y : ℤ) : P.xK S (Sum.inl (i, j)) y = P.pos (P.pE i) (P.pL j) y 0 := rfl

/-- **The last sentence of Proposition 6.6.** Let `(x, τ)` be a private cell of `P` with the run `[a, b)`. Suppose
that `τ > τ_t` if `a = c_t` for a node `t`, and that `τ < τ_t` if `b = ρ_t` for a node `t`. Then the copy of
`[a, b)` in every base copy is the run of a private cell of `P'`. -/
theorem priv_base (hP : P.Good) (hS : P.NodesGood S) (i j : P.O) {x τ a b : ℤ} (h : Priv P.region x τ a b)
    (ha : ∀ t, a = S.c t → S.tau t < τ) (hb : ∀ t, b = S.rho t → τ < S.tau t) :
    Priv (P.step S).region (P.phi S (Sum.inl (i, j)) x) ((τ + 1) * P.W S) (P.xK S (Sum.inl (i, j)) a)
      (P.xK S (Sum.inl (i, j)) b) := by
  obtain ⟨hx, hτ⟩ := cell_mem hP h.mem
  obtain ⟨la, lb⟩ := run_mem hP h.run
  have hM := hP.M_pos
  have hW := W_pos (S := S) hP
  have hT := T_two hP
  have hs := clean_event (S := S) hP τ
  have hst := st_event (S := S) hP (i, j) τ
  have hs' : 0 ≤ (τ + 1) * P.W S ∧ (τ + 1) * P.W S < P.T' S := by
    have h1 := mulW (S := S) hP (show 0 ≤ τ + 1 by omega)
    have h2 := mulW (S := S) hP (show τ + 1 ≤ P.T + 1 by omega)
    have e : P.T' S = (P.T + 1) * P.W S + P.W S := by unfold T'; ring
    rw [zero_mul] at h1
    omega
  have hab := h.run.lt
  refine ⟨⟨(xK_lt hP hS _ (lx la) (lx lb)).2 hab, ?_, fun h1 => ?_, fun h1 => ?_⟩, (xK_le_phi hP hS _ (lx la) (lx hx)).2 h.left,
    (phi_lt_xK hP hS _ (lx lb) (lx hx)).2 h.right, fun y' a' b' r r1 r2 r3 => ?_⟩
  · refine full_copy hP hS _ hs' la.1.le hab.le lb.2.le ?_
    rw [hst]
    exact h.run.mem
  · rw [xB, pos_sub_one] at h1
    rcases cover_clean hP hS hs la (dig (by omega)) h1 with ⟨u, k1, k2, k3⟩ | ⟨t, k1, _⟩ | ⟨t, k1, k2, _⟩
    · rw [hst] at k1
      exact run_not_left hP h.run k1 (by omega)
    · obtain ⟨u, _, e⟩ := run_left h.run
      obtain ⟨v, _, e'⟩ := hS.rho_side t
      exact hP.sides u v (by omega)
    · have k3 := (after_event hP (Sum.inr (t, j) : P.Ins S) τ).1 (ha t k1)
      omega
  · rw [xB] at h1
    rcases cover_clean hP hS hs lb (dig (by omega)) h1 with ⟨u, k1, k2, k3⟩ | ⟨t, k1, k2, _⟩ | ⟨t, k1, _⟩
    · rw [hst] at k1
      exact run_not_right hP h.run k1 (by omega)
    · have k3 := (after_event hP (Sum.inl (t, i) : P.Ins S) τ).2 (hb t k1).le
      omega
    · obtain ⟨u, _, e⟩ := run_right h.run
      obtain ⟨v, _, e'⟩ := hS.c_side t
      exact hP.sides v u (by omega)
  · have k := transfer hP hS (Sum.inl (i, j)) (P.Clean S) (fun s z k1 k2 k3 => base_free hP hS k1 k2 k3)
      (fun s s' σ k1 k2 => between_base hP (i, j) k1 k2) h hs hst r r1 r2 r3
    exact ⟨k.1, k.2.1⟩

/-! ## The two pairs of a node, (2) -/

/-- From the last moment of the period of `C_(t,i)` on, the right stub covers the columns between the copies of
the sides `pL j` and `qL j` in the block of `B_(i,j)`. -/
theorem full_C (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (i j : P.O) {s : ℤ} (hs : 0 ≤ s ∧ s < P.T' S)
    (h : P.beta S (Sum.inl (t, i)) + P.T ≤ s + 1) :
    Full (P.step S).region s (P.pos (P.pE i) (P.pL j) (S.rho t) (-1))
      (P.pos (P.pE i) (P.pL j) (S.rho t) (P.qL j - P.pL j)) := by
  have h1 : P.Act (P.st S (Sum.inr (Sum.inl (t, i))) s) (P.lat j) := by
    rw [st_late hP h]; exact act_lat hP j
  have h2 := rect_full hP hS _ hs h1
  have e1 : P.xK S (Sum.inr (Sum.inl (t, i))) (P.pL j) = P.pos (P.pE i) (P.pL j) (S.rho t) (-1) := by
    show P.pos (P.pE i) (P.sC (P.pL j)).1 (S.rho t) (P.sC (P.pL j)).2 = _
    rw [(sC_pL hP j).1, (sC_pL hP j).2]
  have e2 : P.xK S (Sum.inr (Sum.inl (t, i))) (P.qL j) = P.pos (P.pE i) (P.pL j) (S.rho t) (P.qL j - P.pL j) := by
    show P.pos (P.pE i) (P.sC (P.qL j)).1 (S.rho t) (P.sC (P.qL j)).2 = _
    rw [(sC_qL hP j).1, (sC_qL hP j).2]
  rw [← e1, ← e2]
  exact h2

/-- Until the first moment of the period of `D_(t,j)`, the left stub covers the columns between the copies of the
sides `pE i` and `qE i` in the block of `B_(i,j)`. -/
theorem full_D (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (i j : P.O) {s : ℤ} (hs : 0 ≤ s ∧ s < P.T' S)
    (h : s ≤ P.beta S (Sum.inr (t, j))) :
    Full (P.step S).region s (P.pos (P.pE i) (P.pL j) (S.c t) (P.pE i - P.qE i)) (P.pos (P.pE i) (P.pL j) (S.c t) 1) := by
  have h1 : P.Act (P.st S (Sum.inr (Sum.inr (t, j))) s) (P.ear i) := by
    rw [st_early hP h]; exact act_ear hP i
  have h2 := rect_full hP hS _ hs h1
  have e1 : P.xK S (Sum.inr (Sum.inr (t, j))) (P.pE i) = P.pos (P.pE i) (P.pL j) (S.c t) (P.pE i - P.qE i) := by
    show P.pos (P.sD (P.pE i)).1 (P.pL j) (S.c t) (P.sD (P.pE i)).2 = _
    rw [(sD_pE hP i).1, (sD_pE hP i).2]
  have e2 : P.xK S (Sum.inr (Sum.inr (t, j))) (P.qE i) = P.pos (P.pE i) (P.pL j) (S.c t) 1 := by
    show P.pos (P.sD (P.qE i)).1 (P.pL j) (S.c t) (P.sD (P.qE i)).2 = _
    rw [(sD_qE hP i).1, (sD_qE hP i).2]
  rw [← e1, ← e2]
  exact h2

/-- the left end of the first pair of a node, as a word -/
theorem stubL (hP : P.Good) (t : S.N) (i j : P.O) :
    P.xK S (Sum.inr (Sum.inr (t, j))) (P.pE i) = P.pos (P.pE i) (P.pL j) (S.c t) (P.pE i - P.qE i) := by
  show P.pos (P.sD (P.pE i)).1 (P.pL j) (S.c t) (P.sD (P.pE i)).2 = _
  rw [(sD_pE hP i).1, (sD_pE hP i).2]
/-- the right end of the second pair of a node, as a word -/
theorem stubR (hP : P.Good) (t : S.N) (i j : P.O) :
    P.xK S (Sum.inr (Sum.inl (t, i))) (P.qL j) = P.pos (P.pE i) (P.pL j) (S.rho t) (P.qL j - P.pL j) := by
  show P.pos (P.pE i) (P.sC (P.qL j)).1 (S.rho t) (P.sC (P.qL j)).2 = _
  rw [(sC_qL hP j).1, (sC_qL hP j).2]

/-- **The first pair of the node `t`.** At the first moment of the period of `C_(t,i)`, the node gives a private
cell in `B_(i,j)` whose run begins with the left stub, at the side `pE i` of `D_(t,j)`, and ends at the side `ρ_t`
of `B_(i,j)`. -/
theorem priv_left (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (i j : P.O) :
    Priv (P.step S).region (P.phi S (Sum.inl (i, j)) (S.u t)) (P.beta S (Sum.inl (t, i)))
      (P.xK S (Sum.inr (Sum.inr (t, j))) (P.pE i)) (P.xK S (Sum.inl (i, j)) (S.rho t)) := by
  have hv := hS.priv t
  obtain ⟨hx, _⟩ := cell_mem hP hv.mem
  have lc := c_mem hP hS t
  have lr := rho_mem hP hS t
  have hcr := hv.run.lt
  have hT := T_two hP
  have hM := hP.M_pos
  have l1 := hP.pE_mem i
  have l2 := hP.qE_mem i
  have l3 := hP.pqE i
  have dj := dl hP (hP.pL_mem j)
  have dc := dl hP lc
  have dr := dl hP lr
  have d0 : P.Dig 0 := dig (by omega)
  have d1 : P.Dig 1 := dig (by omega)
  have ds : P.Dig (P.pE i - P.qE i) := dig (by omega)
  have ds' : P.Dig (P.pE i - P.qE i - 1) := dig (by omega)
  have hs := clean_first (S := S) hP (Sum.inl (t, i))
  have bm := beta_mem hP hS (Sum.inl (t, i))
  have bCD := beta_CD (S := S) hP t i j
  have hst : P.st S (Sum.inl (i, j)) (P.beta S (Sum.inl (t, i))) = S.tau t :=
    st_base_period hP (i, j) (κ := Sum.inl (t, i)) le_rfl (by omega)
  have q1 := (xK_le_phi hP hS (Sum.inl (i, j)) (lx lc) (lx hx)).2 hv.left
  have q2 := (phi_lt_xK hP hS (Sum.inl (i, j)) (lx lr) (lx hx)).2 hv.right
  rw [stubL hP]
  rw [xB] at q1 q2 ⊢
  have w1 : P.pos (P.pE i) (P.pL j) (S.c t) (P.pE i - P.qE i) ≤ P.pos (P.pE i) (P.pL j) (S.c t) 0 :=
    (pos_le dj dc ds dj dc d0).2 (by omega)
  have w2 : P.pos (P.pE i) (P.pL j) (S.c t) 0 < P.pos (P.pE i) (P.pL j) (S.c t) 1 :=
    (pos_lt dj dc d0 dj dc d1).2 (by omega)
  have w3 : P.pos (P.pE i) (P.pL j) (S.c t) 0 < P.pos (P.pE i) (P.pL j) (S.rho t) 0 :=
    (pos_lt dj dc d0 dj dr d0).2 (by omega)
  have hs' : 0 ≤ P.beta S (Sum.inl (t, i)) ∧ P.beta S (Sum.inl (t, i)) < P.T' S := by omega
  have f1 := full_D hP hS t i j hs' (by omega)
  have f2 := full_copy hP hS (Sum.inl (i, j)) hs' lc.1.le hcr.le lr.2.le (by rw [hst]; exact hv.run.mem)
  rw [xB, xB] at f2
  refine ⟨⟨by omega, fun z z1 z2 => ?_, fun h1 => ?_, fun h1 => ?_⟩, by omega, q2, fun y' a' b' r r1 r2 r3 => ?_⟩
  · rcases lt_or_ge z (P.pos (P.pE i) (P.pL j) (S.c t) 1) with z3 | z3
    · exact f1 z z1 z3
    · exact f2 z (by omega) z2
  · rw [pos_sub_one] at h1
    rcases cover_clean hP hS hs lc ds' h1 with ⟨u, k1, k2, k3⟩ | ⟨t', k1, _⟩ | ⟨t', k1, k2, k3⟩
    · rw [hst] at k1
      exact run_not_left hP hv.run k1 (by omega)
    · exact c_ne_rho hP hS t t' k1
    · omega
  · rcases cover_clean hP hS hs lr d0 h1 with ⟨u, k1, k2, k3⟩ | ⟨t', k1, k2, _⟩ | ⟨t', k1, _⟩
    · rw [hst] at k1
      exact run_not_right hP hv.run k1 (by omega)
    · have e := hS.rho_inj t t' k1
      subst e
      omega
    · exact c_ne_rho hP hS t' t k1.symm
  · have k := transfer hP hS (Sum.inl (i, j)) (P.Clean S) (fun s z k1 k2 k3 => base_free hP hS k1 k2 k3)
      (fun s s' σ k1 k2 => between_base hP (i, j) k1 k2) hv hs hst r r1 r2 r3
    rw [xB, xB] at k
    refine ⟨?_, k.2.1⟩
    have hy := ((mem_step hP hS).1 (r.mem _ r1 r2)).1
    rcases le_or_gt y' (P.beta S (Sum.inr (t, j))) with c1 | c1
    · -- the left stub is still active
      exact (r.of_full (x := P.pos (P.pE i) (P.pL j) (S.c t) 0) k.1 (by omega) (full_D hP hS t i j hy c1) w1 w2).1
    · -- the left stub has ended, so the right stub is active; but it was not active at the first moment
      exfalso
      have lq := hP.pqL j
      have l4 := hP.pL_mem j
      have l5 := hP.qL_mem j
      have dq : P.Dig (P.qL j - P.pL j) := dig (by omega)
      have dn : P.Dig (-1) := dig (by omega)
      have w4 : P.pos (P.pE i) (P.pL j) (S.rho t) 0 < P.pos (P.pE i) (P.pL j) (S.rho t) (P.qL j - P.pL j) :=
        (pos_lt dj dr d0 dj dr dq).2 (by omega)
      have e1 := P.pos_sub_one (P.pE i) (P.pL j) (S.rho t) 0
      have e2 : (0 : ℤ) - 1 = -1 := by omega
      rw [e2] at e1
      have k3 := (r.of_full (x := P.pos (P.pE i) (P.pL j) (S.rho t) (-1)) (by omega) (by omega)
        (full_C hP hS t i j hy (by omega)) le_rfl (by omega)).2
      have h1 := r3 _ Finset.left_mem_uIcc (P.pos (P.pE i) (P.pL j) (S.rho t) 0) (by omega) (by omega)
      rcases cover_clean hP hS hs lr d0 h1 with ⟨u, k1, k2, k4⟩ | ⟨t', k1, k2, _⟩ | ⟨t', k1, _⟩
      · rw [hst] at k1
        exact run_not_right hP hv.run k1 (by omega)
      · have e := hS.rho_inj t t' k1
        subst e
        omega
      · exact c_ne_rho hP hS t' t k1.symm

/-- **The second pair of the node `t`.** At the last moment of the period of `D_(t,j)`, the node gives a private
cell in `B_(i,j)` whose run begins at the side `c_t` of `B_(i,j)` and ends with the right stub, at the side `qL j`
of `C_(t,i)`. -/
theorem priv_right (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (i j : P.O) :
    Priv (P.step S).region (P.phi S (Sum.inl (i, j)) (S.u t)) (P.beta S (Sum.inr (t, j)) + P.T - 1)
      (P.xK S (Sum.inl (i, j)) (S.c t)) (P.xK S (Sum.inr (Sum.inl (t, i))) (P.qL j)) := by
  have hv := hS.priv t
  obtain ⟨hx, _⟩ := cell_mem hP hv.mem
  have lc := c_mem hP hS t
  have lr := rho_mem hP hS t
  have hcr := hv.run.lt
  have hT := T_two hP
  have hM := hP.M_pos
  have l1 := hP.pL_mem j
  have l2 := hP.qL_mem j
  have l3 := hP.pqL j
  have dj := dl hP (hP.pL_mem j)
  have dc := dl hP lc
  have dr := dl hP lr
  have d0 : P.Dig 0 := dig (by omega)
  have dn : P.Dig (-1) := dig (by omega)
  have ds : P.Dig (P.qL j - P.pL j) := dig (by omega)
  have hs := clean_last (S := S) hP (Sum.inr (t, j))
  have bm := beta_mem hP hS (Sum.inr (t, j))
  have bm' := beta_mem hP hS (Sum.inl (t, i))
  have bCD := beta_CD (S := S) hP t i j
  have hst : P.st S (Sum.inl (i, j)) (P.beta S (Sum.inr (t, j)) + P.T - 1) = S.tau t :=
    st_base_period hP (i, j) (κ := Sum.inr (t, j)) (by omega) (by omega)
  have q1 := (xK_le_phi hP hS (Sum.inl (i, j)) (lx lc) (lx hx)).2 hv.left
  have q2 := (phi_lt_xK hP hS (Sum.inl (i, j)) (lx lr) (lx hx)).2 hv.right
  rw [stubR hP]
  rw [xB] at q1 q2 ⊢
  have w1 : P.pos (P.pE i) (P.pL j) (S.c t) 0 < P.pos (P.pE i) (P.pL j) (S.rho t) 0 :=
    (pos_lt dj dc d0 dj dr d0).2 (by omega)
  have w2 : P.pos (P.pE i) (P.pL j) (S.rho t) 0 < P.pos (P.pE i) (P.pL j) (S.rho t) (P.qL j - P.pL j) :=
    (pos_lt dj dr d0 dj dr ds).2 (by omega)
  have e1 := P.pos_sub_one (P.pE i) (P.pL j) (S.rho t) 0
  have e2 : (0 : ℤ) - 1 = -1 := by omega
  rw [e2] at e1
  have hs' : 0 ≤ P.beta S (Sum.inr (t, j)) + P.T - 1 ∧ P.beta S (Sum.inr (t, j)) + P.T - 1 < P.T' S := by omega
  have f1 := full_C hP hS t i j hs' (by omega)
  have f2 := full_copy hP hS (Sum.inl (i, j)) hs' lc.1.le hcr.le lr.2.le (by rw [hst]; exact hv.run.mem)
  rw [xB, xB] at f2
  have hleft : (P.pos (P.pE i) (P.pL j) (S.c t) (-1), P.beta S (Sum.inr (t, j)) + P.T - 1) ∉ (P.step S).region := by
    intro h1
    rcases cover_clean hP hS hs lc dn h1 with ⟨u, k1, k2, k3⟩ | ⟨t', k1, _⟩ | ⟨t', k1, k2, k3⟩
    · rw [hst] at k1
      exact run_not_left hP hv.run k1 (by omega)
    · exact c_ne_rho hP hS t t' k1
    · have e := hS.c_inj t t' k1
      subst e
      omega
  have e3 := P.pos_sub_one (P.pE i) (P.pL j) (S.c t) 0
  rw [e2] at e3
  refine ⟨⟨by omega, fun z z1 z2 => ?_, fun h1 => ?_, fun h1 => ?_⟩, q1, by omega, fun y' a' b' r r1 r2 r3 => ?_⟩
  · rcases lt_or_ge z (P.pos (P.pE i) (P.pL j) (S.rho t) 0) with z3 | z3
    · exact f2 z z1 z3
    · exact f1 z (by omega) z2
  · rw [e3] at h1
    exact hleft h1
  · rcases cover_clean hP hS hs lr ds h1 with ⟨u, k1, k2, k3⟩ | ⟨t', k1, k2, k3⟩ | ⟨t', k1, _⟩
    · rw [hst] at k1
      exact run_not_right hP hv.run k1 (by omega)
    · omega
    · exact c_ne_rho hP hS t' t k1.symm
  · have k := transfer hP hS (Sum.inl (i, j)) (P.Clean S) (fun s z k1 k2 k3 => base_free hP hS k1 k2 k3)
      (fun s s' σ k1 k2 => between_base hP (i, j) k1 k2) hv hs hst r r1 r2 r3
    rw [xB, xB] at k
    refine ⟨k.1, ?_⟩
    have hy := ((mem_step hP hS).1 (r.mem _ r1 r2)).1
    rcases le_or_gt (P.beta S (Sum.inl (t, i)) + P.T) (y' + 1) with c1 | c1
    · -- the right stub is already active
      exact (r.of_full (x := P.pos (P.pE i) (P.pL j) (S.rho t) (-1)) (by omega) (by omega)
        (full_C hP hS t i j hy c1) le_rfl (by omega)).2
    · -- the right stub is not active before this copy runs, so the left stub is active; but it was no longer active at the last moment
      exfalso
      have l4 := hP.pqE i
      have l5 := hP.pE_mem i
      have l6 := hP.qE_mem i
      have dq : P.Dig (P.pE i - P.qE i) := dig (by omega)
      have d1 : P.Dig 1 := dig (by omega)
      have w4 : P.pos (P.pE i) (P.pL j) (S.c t) (P.pE i - P.qE i) < P.pos (P.pE i) (P.pL j) (S.c t) 0 :=
        (pos_lt dj dc dq dj dc d0).2 (by omega)
      have w5 : P.pos (P.pE i) (P.pL j) (S.c t) 0 < P.pos (P.pE i) (P.pL j) (S.c t) 1 :=
        (pos_lt dj dc d0 dj dc d1).2 (by omega)
      have k3 := (r.of_full (x := P.pos (P.pE i) (P.pL j) (S.c t) 0) k.1 (by omega)
        (full_D hP hS t i j hy (by omega)) (by omega) w5).1
      exact hleft (r3 _ Finset.left_mem_uIcc _ (by omega) (by omega))

/-! ## The pairs (1) -/

/-- **The pairs (1).** Let `[a, b)` be the run of a private cell of `P`, but not the run of a node. Then for every
base copy `B_(i,j)`, there is a private cell of `P'` whose run begins at the copy of `a`, or possibly at the side
`pE i` of `D_(t,j)` if `a = c_t`, and ends at the copy of `b`, or possibly at the side `qL j` of `C_(t,i)` if
`b = ρ_t`. -/
theorem priv_some (hP : P.Good) (hS : P.NodesGood S) (i j : P.O) {x τ a b : ℤ} (h : Priv P.region x τ a b)
    (hn : ∀ t, ¬ (a = S.c t ∧ b = S.rho t)) :
    ∃ x' s' a' b', Priv (P.step S).region x' s' a' b' ∧
      (a' = P.xK S (Sum.inl (i, j)) a ∨ ∃ t, a = S.c t ∧ a' = P.xK S (Sum.inr (Sum.inr (t, j))) (P.pE i)) ∧
      (b' = P.xK S (Sum.inl (i, j)) b ∨ ∃ t, b = S.rho t ∧ b' = P.xK S (Sum.inr (Sum.inl (t, i))) (P.qL j)) := by
  obtain ⟨hx, hτ⟩ := cell_mem hP h.mem
  obtain ⟨la, lb⟩ := run_mem hP h.run
  have hM := hP.M_pos
  have hW := W_pos (S := S) hP
  have hT := T_two hP
  have hs := clean_event (S := S) hP τ
  have hst := st_event (S := S) hP (i, j) τ
  have hs' : 0 ≤ (τ + 1) * P.W S ∧ (τ + 1) * P.W S < P.T' S := by
    have h1 := mulW (S := S) hP (show 0 ≤ τ + 1 by omega)
    have h2 := mulW (S := S) hP (show τ + 1 ≤ P.T + 1 by omega)
    have e : P.T' S = (P.T + 1) * P.W S + P.W S := by unfold T'; ring
    rw [zero_mul] at h1
    omega
  have hab := h.run.lt
  have q1 := (xK_le_phi hP hS (Sum.inl (i, j)) (lx la) (lx hx)).2 h.left
  have q2 := (phi_lt_xK hP hS (Sum.inl (i, j)) (lx lb) (lx hx)).2 h.right
  have f0 := full_copy hP hS (Sum.inl (i, j)) hs' la.1.le hab.le lb.2.le (by rw [hst]; exact h.run.mem)
  obtain ⟨s', a', b', hp, hf⟩ := exists_priv (f0 _ q1 q2)
  have k := transfer hP hS (Sum.inl (i, j)) (P.Clean S) (fun s z k1 k2 k3 => base_free hP hS k1 k2 k3)
    (fun s s' σ k1 k2 => between_base hP (i, j) k1 k2) h hs hst hp.run hp.left hp.right hf
  obtain ⟨k1, k2, k3⟩ := k
  have hy := ((mem_step hP hS).1 hp.mem).1
  -- no rectangle that goes on to an end of the block has a column in the run
  have wide : ∀ α β c z, Full (P.step S).region s' α β → a' ≤ c → c < b' → α ≤ c → c < β → (z = -P.M ∨ z = P.M) →
      α ≤ P.phi S (Sum.inl (i, j)) z → P.phi S (Sum.inl (i, j)) z < β → False := by
    intro α β c z m1 m2 m3 m4 m5 m6 m7 m8
    have m9 := hp.run.of_full m2 m3 m1 m4 m5
    exact ends_free hP hS (i := i) (j := j) hs m6 (hf _ Finset.left_mem_uIcc _ (by omega) (by omega))
  have dj := dl hP (hP.pL_mem j)
  have da := dl hP la
  have db := dl hP lb
  have d0 : P.Dig 0 := dig (by omega)
  have dn : P.Dig (-1) := dig (by omega)
  have e2 : (0 : ℤ) - 1 = -1 := by omega
  have e3 := P.pos_sub_one (P.pE i) (P.pL j) a 0
  have e4 := P.pos_sub_one (P.pE i) (P.pL j) b 0
  rw [e2] at e3 e4
  rw [xB] at k1 k2 q1 q2
  have hab' : P.pos (P.pE i) (P.pL j) a 0 < P.pos (P.pE i) (P.pL j) b 0 := by omega
  obtain ⟨ua, _, ea⟩ := run_left h.run
  obtain ⟨ub, _, eb⟩ := run_right h.run
  refine ⟨_, s', a', b', hp, ?_, ?_⟩
  · rcases k1.eq_or_lt with c1 | c1
    · exact Or.inl c1
    · refine Or.inr ?_
      have h1 := hp.run.mem (P.pos (P.pE i) (P.pL j) a (-1)) (by omega) (by omega)
      rcases cover_any hP hS la dn h1 with ⟨u, m1, m2, m3⟩ | ⟨t, u, m1, _⟩ | ⟨t, u, m1, m2, m3, m4⟩ |
        ⟨α, β, z, m1, m2, m3, m4, m5⟩
      · exact (run_not_left hP k3 m1 (by omega)).elim
      · obtain ⟨v, _, e'⟩ := hS.rho_side t
        exact (hP.sides ua v (by omega)).elim
      · refine ⟨t, m1, ?_⟩
        have c2 : s' < P.beta S (Sum.inr (t, j)) := by
          by_contra c2
          rcases lt_or_ge s' (P.beta S (Sum.inr (t, j)) + P.T) with c3 | c3
          · have n1 := st_base_period hP (i, j) (κ := Sum.inr (t, j)) (not_lt.1 c2) c3
            have n2 : P.tauI S (Sum.inr (t, j)) = S.tau t := rfl
            rw [n1, n2] at k3
            have hv := (hS.priv t).run
            have n3 := hv.lt
            exact hn t ⟨m1, (k3.unique le_rfl hab hv (by omega) (by omega)).2⟩
          · rw [st_late hP (by omega)] at m2
            obtain ⟨o, rfl⟩ := act_last hP m2
            exact win_DL hP m3
        have l1 := hP.pE_mem i
        have l2 := hP.qE_mem i
        have l3 := hP.pqE i
        have dq : P.Dig (P.pE i - P.qE i) := dig (by omega)
        have dq' : P.Dig (P.pE i - P.qE i - 1) := dig (by omega)
        have d1 : P.Dig 1 := dig (by omega)
        have w4 : P.pos (P.pE i) (P.pL j) a (P.pE i - P.qE i) ≤ P.pos (P.pE i) (P.pL j) a (-1) :=
          (pos_le dj da dq dj da dn).2 (by omega)
        have w5 : P.pos (P.pE i) (P.pL j) a (-1) < P.pos (P.pE i) (P.pL j) a 1 :=
          (pos_lt dj da dn dj da d1).2 (by omega)
        have f1 := full_D hP hS t i j hy c2.le
        rw [stubL hP]
        rw [← m1] at f1 ⊢
        have n4 := (hp.run.of_full (x := P.pos (P.pE i) (P.pL j) a (-1)) (by omega) (by omega) f1 w4 w5).1
        rcases n4.eq_or_lt with c3 | c3
        · exact c3
        · exfalso
          have e5 := P.pos_sub_one (P.pE i) (P.pL j) a (P.pE i - P.qE i)
          have h2 := hp.run.mem (P.pos (P.pE i) (P.pL j) a (P.pE i - P.qE i - 1)) (by omega) (by omega)
          rcases cover_any hP hS la dq' h2 with ⟨u, m1, m2, m3⟩ | ⟨t', u, m1, _⟩ | ⟨t', u, m1, m2, m3, m4⟩ |
            ⟨α, β, z, m1, m2, m3, m4, m5⟩
          · exact run_not_left hP k3 m1 (by omega)
          · obtain ⟨v, _, e'⟩ := hS.rho_side t'
            exact hP.sides ua v (by omega)
          · omega
          · exact wide α β _ z m1 (by omega) (by omega) m2.1 m2.2 m3 m4 m5
      · exact (wide α β _ z m1 (by omega) (by omega) m2.1 m2.2 m3 m4 m5).elim
  · rcases k2.eq_or_lt with c1 | c1
    · exact Or.inl c1.symm
    · refine Or.inr ?_
      have h1 := hp.run.mem (P.pos (P.pE i) (P.pL j) b 0) (by omega) c1
      rcases cover_any hP hS lb d0 h1 with ⟨u, m1, m2, m3⟩ | ⟨t, u, m1, m2, m3, m4⟩ | ⟨t, u, m1, _⟩ |
        ⟨α, β, z, m1, m2, m3, m4, m5⟩
      · exact (run_not_right hP k3 m1 (by omega)).elim
      · refine ⟨t, m1, ?_⟩
        have c2 : P.beta S (Sum.inl (t, i)) + P.T ≤ s' + 1 := by
          by_contra c2
          rcases lt_or_ge (P.beta S (Sum.inl (t, i))) s' with c3 | c3
          · have n1 := st_base_period hP (i, j) (κ := Sum.inl (t, i)) c3.le (by omega)
            have n2 : P.tauI S (Sum.inl (t, i)) = S.tau t := rfl
            rw [n1, n2] at k3
            have hv := (hS.priv t).run
            have n3 := hv.lt
            exact hn t ⟨(k3.unique (x := b - 1) (by omega) (by omega) hv (by omega) (by omega)).1, m1⟩
          · rw [st_early hP c3] at m2
            obtain ⟨o, rfl⟩ := act_first hP m2
            exact win_CE hP m3
        have l1 := hP.pL_mem j
        have l2 := hP.qL_mem j
        have l3 := hP.pqL j
        have dq : P.Dig (P.qL j - P.pL j) := dig (by omega)
        have w4 : P.pos (P.pE i) (P.pL j) b (-1) ≤ P.pos (P.pE i) (P.pL j) b 0 :=
          (pos_le dj db dn dj db d0).2 (by omega)
        have w5 : P.pos (P.pE i) (P.pL j) b 0 < P.pos (P.pE i) (P.pL j) b (P.qL j - P.pL j) :=
          (pos_lt dj db d0 dj db dq).2 (by omega)
        have f1 := full_C hP hS t i j hy c2
        rw [stubR hP]
        rw [← m1] at f1 ⊢
        have n4 := (hp.run.of_full (x := P.pos (P.pE i) (P.pL j) b 0) (by omega) c1 f1 w4 w5).2
        rcases n4.eq_or_lt with c3 | c3
        · exact c3.symm
        · exfalso
          have h2 := hp.run.mem (P.pos (P.pE i) (P.pL j) b (P.qL j - P.pL j)) (by omega) c3
          rcases cover_any hP hS lb dq h2 with ⟨u, m1, m2, m3⟩ | ⟨t', u, m1, m2, m3, m4⟩ | ⟨t', u, m1, _⟩ |
            ⟨α, β, z, m1, m2, m3, m4, m5⟩
          · exact run_not_right hP k3 m1 (by omega)
          · omega
          · obtain ⟨v, _, e'⟩ := hS.c_side t'
            exact hP.sides v ub (by omega)
          · exact wide α β _ z m1 (by omega) (by omega) m2.1 m2.2 m3 m4 m5
      · obtain ⟨v, _, e'⟩ := hS.c_side t
        exact (hP.sides v ub (by omega)).elim
      · exact (wide α β _ z m1 (by omega) c1 m2.1 m2.2 m3 m4 m5).elim

end RectangleCovers.TPlan
