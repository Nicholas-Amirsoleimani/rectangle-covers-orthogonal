module

public import RectangleCovers.DelTime

/-! # Private cells of `P'` in the inserted copies (Section 6.5)

`transfer` takes the place of Lemmas 6.8 and 6.9. The lemmas `in_B`, `in_C0`, `in_CT`, `in_D0` and `in_DT` say
which columns of `P'` a rectangle of a copy can contain. From them we get columns that only one copy can cover
(`base_free`, `free_C`, `free_D`). Then follow the pairs (3) of Proposition 6.6 (`priv_C`, `priv_D`). The pairs
(1) and (2) are in `RectangleCovers.DelBase`. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.TPlan
variable {P : TPlan} {S : Nodes}

/-- The columns of `P` lie between `-M` and `M`, and the rows lie in `[0, T)`. -/
theorem cell_mem (hP : P.Good) {x σ : ℤ} (h : (x, σ) ∈ P.region) : (-P.M < x ∧ x < P.M) ∧ (0 ≤ σ ∧ σ < P.T) := by
  obtain ⟨i, h1, h2⟩ := mem_region.1 h
  have h3 : P.s i ≤ σ ∧ σ < P.e i := h2
  have h4 := hP.l_mem i
  have h5 := hP.r_mem i
  have h6 := s_mem hP i
  have h7 := e_mem hP i
  omega

/-- The ends of a run lie strictly between `-M` and `M`. -/
theorem run_mem (hP : P.Good) {σ a b : ℤ} (h : RowRun P.region σ a b) : (-P.M < a ∧ a < P.M) ∧ (-P.M < b ∧ b < P.M) := by
  obtain ⟨i, _, e⟩ := run_left h
  obtain ⟨j, _, e'⟩ := run_right h
  rw [← e, ← e']
  exact ⟨hP.l_mem i, hP.r_mem j⟩

/-- Lemma 6.8(a): if the state of the copy `K = k` at the moment `s` is a row of `P` that is full from `α` to `β`,
then row `s` of `P'` is full from `K α` to `K β`. -/
theorem full_copy (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {s α β : ℤ} (hs : 0 ≤ s ∧ s < P.T' S)
    (hα : -P.M ≤ α) (hαβ : α ≤ β) (hβ : β ≤ P.M) (h : Full P.region (P.st S k s) α β) :
    Full (P.step S).region s (P.xK S k α) (P.xK S k β) := by
  have key : ∀ n : ℕ, α + n ≤ β → Full (P.step S).region s (P.xK S k α) (P.xK S k (α + n)) := by
    intro n
    induction n with
    | zero =>
      intro _ z z1 z2
      have e : α + ((0 : ℕ) : ℤ) = α := by omega
      rw [e] at z2
      omega
    | succ n ih =>
      intro hn z z1 z2
      have e : α + ((n + 1 : ℕ) : ℤ) = α + n + 1 := by omega
      rw [e] at z2
      rcases lt_or_ge z (P.xK S k (α + n)) with h1 | h1
      · exact ih (by omega) z z1 h1
      · obtain ⟨i, hi, hi'⟩ := mem_region.1 (h (α + n) (by omega) (by omega))
        have h2 := (xK_le hP hS k (y := P.l i) (z := α + n) (lx (hP.l_mem i)) (by omega)).2 hi.1
        have h3 := (xK_le hP hS k (y := α + n + 1) (z := P.r i) (by omega) (lx (hP.r_mem i))).2 (by omega)
        exact (mem_step hP hS).2 ⟨hs, k, i, hi', by omega, by omega⟩
  have h2 := key (β - α).toNat (by omega)
  have e : α + ((β - α).toNat : ℤ) = β := by omega
  rw [e] at h2
  exact h2

/-- **Lemma 6.9**, as far as it is needed. Let `(x, τ)` be a private cell of `P` with the run `[a, b)`, and let
the copy `K = k` be in state `τ` at the moment `s`. Suppose that the cell `(φ_K(x), s)` of `P'` sees the row `s'`,
where its column has the run `[a', b')`. Then this run contains the columns from `K a` to `K b`, and `[a, b)` is
also the run of `x` in the state in which `K` is at the moment `s'`.

`Cl` stands for the moments that are clean for `K`, and `s` is one of them. Only two properties of such moments
are used: if a column `φ_K(z)` is covered then, `K` itself covers it (`h2`); and (6.4) holds (`h3`). -/
theorem transfer (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) (Cl : ℤ → Prop)
    (h2 : ∀ s z, Cl s → -P.M ≤ z ∧ z ≤ P.M → (P.phi S k z, s) ∈ (P.step S).region → (z, P.st S k s) ∈ P.region)
    (h3 : ∀ s s' σ, Cl s → σ ∈ Finset.uIcc (P.st S k s) (P.st S k s') →
      ∃ s'' ∈ Finset.uIcc s s', Cl s'' ∧ P.st S k s'' = σ)
    {x τ a b s s' a' b' : ℤ} (h : Priv P.region x τ a b) (hs : Cl s) (hτ : P.st S k s = τ)
    (r : RowRun (P.step S).region s' a' b') (x1 : a' ≤ P.phi S k x) (x2 : P.phi S k x < b')
    (full : ∀ w ∈ Finset.uIcc s s', Full (P.step S).region w a' b') :
    a' ≤ P.xK S k a ∧ P.xK S k b ≤ b' ∧ RowRun P.region (P.st S k s') a b := by
  have hx := lx (cell_mem hP h.mem).1
  have hs' := ((mem_step hP hS).1 (r.mem _ x1 x2)).1
  have m1 : (x, P.st S k s') ∈ P.region := by
    obtain ⟨s₁, j1, j2, j3⟩ := h3 s s' (P.st S k s') hs Finset.right_mem_uIcc
    have h4 := h2 s₁ x j2 hx (full s₁ j1 _ x1 x2)
    rw [j3] at h4
    exact h4
  obtain ⟨α, β, q1, q2, q3⟩ := exists_rowRun m1
  obtain ⟨lα, lβ⟩ := run_mem hP q1
  have hαβ := q1.lt
  have f1 := full_copy hP hS k hs' lα.1.le hαβ.le lβ.2.le q1.mem
  have y1 := (xK_le_phi hP hS k (lx lα) hx).2 q2
  have y2 := (phi_lt_xK hP hS k (lx lβ) hx).2 q3
  obtain ⟨g1, g2⟩ := r.of_full x1 x2 f1 y1 y2
  have g3 : ∀ w ∈ Finset.uIcc τ (P.st S k s'), Full P.region w α β := by
    intro w hw y w1 w2
    rw [← hτ] at hw
    obtain ⟨s₂, j1, j2, j3⟩ := h3 s s' w hs hw
    have hy : -P.M ≤ y ∧ y ≤ P.M := by omega
    have z1 := (xK_le_phi hP hS k (lx lα) hy).2 w1
    have z2 := (phi_lt_xK hP hS k (lx lβ) hy).2 w2
    have h4 := h2 s₂ y j2 hy (full s₂ j1 _ (by omega) (by omega))
    rw [j3] at h4
    exact h4
  have g4 := h.alone _ α β q1 q2 q3 g3
  have g5 := h.run.of_full h.left h.right (g3 τ Finset.left_mem_uIcc) q2 q3
  have e1 : α = a := by omega
  have e2 : β = b := by omega
  subst e1 e2
  exact ⟨g1, g2, q1⟩

/-! ## Which columns a rectangle contains

The columns of `P'` are written as words `(d1, d2, d3, w)`. -/

/-- A column between the sides `a` and `b` of `B_(i,j)` lies in the block of this copy. Its third digit lies
between `a` and `b`, where `a` itself is possible for `w ≥ 0` and `b` itself for `w < 0`. -/
theorem in_B (hP : P.Good) {i j : P.O} {a b d1 d2 d3 w : ℤ} (ha : -P.M ≤ a ∧ a ≤ P.M) (hb : -P.M ≤ b ∧ b ≤ P.M)
    (h1 : P.Dig d2) (h2 : P.Dig d3) (h3 : P.Dig w) (h : P.xK S (Sum.inl (i, j)) a ≤ P.pos d1 d2 d3 w)
    (h' : P.pos d1 d2 d3 w < P.xK S (Sum.inl (i, j)) b) :
    d1 = P.pE i ∧ d2 = P.pL j ∧ (a < d3 ∨ (a = d3 ∧ 0 ≤ w)) ∧ (d3 < b ∨ (d3 = b ∧ w < 0)) := by
  have hM := hP.M_pos
  have d0 : P.Dig 0 := dig (by omega)
  have dj := dl hP (hP.pL_mem j)
  have k1 : P.pos (P.pE i) (P.pL j) a 0 ≤ P.pos d1 d2 d3 w := h
  have k2 : P.pos d1 d2 d3 w < P.pos (P.pE i) (P.pL j) b 0 := h'
  rw [pos_le dj (dM hP ha) d0 h1 h2 h3] at k1
  rw [pos_lt h1 h2 h3 dj (dM hP hb) d0] at k2
  omega

/-- A column of an early rectangle of `C_(t,i)` lies in no block. -/
theorem in_C0 (hP : P.Good) (hS : P.NodesGood S) {t : S.N} {i : P.O} {u : P.I} {d1 d2 d3 w : ℤ} (hu : P.Act 0 u)
    (h1 : P.Dig d2) (h2 : P.Dig d3) (h3 : P.Dig w) (h : P.xK S (Sum.inr (Sum.inl (t, i))) (P.l u) ≤ P.pos d1 d2 d3 w)
    (h' : P.pos d1 d2 d3 w < P.xK S (Sum.inr (Sum.inl (t, i))) (P.r u)) :
    d1 = P.pE i ∧ d3 = S.rho t ∧ (∀ j, d2 ≠ P.pL j) ∧ w < P.M := by
  obtain ⟨o, rfl⟩ := act_first hP hu
  have l1 := hP.pE_mem o
  have l2 := hP.qE_mem o
  have h0 := hP.pqE o
  have dt := dl hP (rho_mem hP hS t)
  obtain ⟨e1, e2⟩ := sC_ear hP o le_rfl h0.le
  obtain ⟨e3, e4⟩ := sC_ear hP o h0.le le_rfl
  have dg : P.Dig (P.gap P.qL (P.pE o)) := by
    have := sC_mem hP (lx l1)
    rw [e1] at this
    exact dM hP this.1
  have k1 : P.pos (P.pE i) (P.sC (P.pE o)).1 (S.rho t) (P.sC (P.pE o)).2 ≤ P.pos d1 d2 d3 w := h
  have k2 : P.pos d1 d2 d3 w < P.pos (P.pE i) (P.sC (P.qE o)).1 (S.rho t) (P.sC (P.qE o)).2 := h'
  rw [e1, e2, pos_le dg dt (dl hP l1) h1 h2 h3] at k1
  rw [e3, e4, pos_lt h1 h2 h3 dg dt (dl hP l2)] at k2
  refine ⟨by omega, by omega, fun j e => ?_, by omega⟩
  exact gapL_ne hP (P.pE o) j (by omega)

/-- A column of a late rectangle of `C_(t,i)` lies in one of the blocks that begin with `pE i`, in the copy of a
late window around the side `ρ_t`. -/
theorem in_CT (hP : P.Good) (hS : P.NodesGood S) {t : S.N} {i : P.O} {u : P.I} {d1 d2 d3 w : ℤ} (hu : P.Act (P.T - 1) u)
    (h1 : P.Dig d2) (h2 : P.Dig d3) (h3 : P.Dig w) (h : P.xK S (Sum.inr (Sum.inl (t, i))) (P.l u) ≤ P.pos d1 d2 d3 w)
    (h' : P.pos d1 d2 d3 w < P.xK S (Sum.inr (Sum.inl (t, i))) (P.r u)) :
    d1 = P.pE i ∧ d3 = S.rho t ∧ (∃ o, d2 = P.pL o ∧ -1 ≤ w ∧ w < P.qL o - P.pL o) ∧ w < 2 * P.M := by
  obtain ⟨o, rfl⟩ := act_last hP hu
  have hM := hP.M_pos
  have l1 := hP.pL_mem o
  have l2 := hP.qL_mem o
  have dt := dl hP (rho_mem hP hS t)
  obtain ⟨e1, e2⟩ := sC_pL hP o
  obtain ⟨e3, e4⟩ := sC_qL hP o
  have k1 : P.pos (P.pE i) (P.sC (P.pL o)).1 (S.rho t) (P.sC (P.pL o)).2 ≤ P.pos d1 d2 d3 w := h
  have k2 : P.pos d1 d2 d3 w < P.pos (P.pE i) (P.sC (P.qL o)).1 (S.rho t) (P.sC (P.qL o)).2 := h'
  rw [e1, e2, pos_le (dl hP l1) dt (dig (by omega)) h1 h2 h3] at k1
  rw [e3, e4, pos_lt h1 h2 h3 (dl hP l1) dt (dig (by omega))] at k2
  exact ⟨by omega, by omega, ⟨o, by omega, by omega, by omega⟩, by omega⟩

/-- A column of an early rectangle of `D_(t,j)` lies in one of the blocks with the second digit `pL j`, in the
copy of an early window around the side `c_t`. -/
theorem in_D0 (hP : P.Good) (hS : P.NodesGood S) {t : S.N} {j : P.O} {u : P.I} {d1 d2 d3 w : ℤ} (hu : P.Act 0 u)
    (h1 : P.Dig d2) (h2 : P.Dig d3) (h3 : P.Dig w) (h : P.xK S (Sum.inr (Sum.inr (t, j))) (P.l u) ≤ P.pos d1 d2 d3 w)
    (h' : P.pos d1 d2 d3 w < P.xK S (Sum.inr (Sum.inr (t, j))) (P.r u)) :
    d2 = P.pL j ∧ d3 = S.c t ∧ (∃ o, d1 = P.pE o ∧ P.pE o - P.qE o ≤ w ∧ w < 1) ∧ w < P.M := by
  obtain ⟨o, rfl⟩ := act_first hP hu
  have hM := hP.M_pos
  have l1 := hP.pE_mem o
  have l2 := hP.qE_mem o
  have dt := dl hP (c_mem hP hS t)
  have dj := dl hP (hP.pL_mem j)
  obtain ⟨e1, e2⟩ := sD_pE hP o
  obtain ⟨e3, e4⟩ := sD_qE hP o
  have k1 : P.pos (P.sD (P.pE o)).1 (P.pL j) (S.c t) (P.sD (P.pE o)).2 ≤ P.pos d1 d2 d3 w := h
  have k2 : P.pos d1 d2 d3 w < P.pos (P.sD (P.qE o)).1 (P.pL j) (S.c t) (P.sD (P.qE o)).2 := h'
  rw [e1, e2, pos_le dj dt (dig (by omega)) h1 h2 h3] at k1
  rw [e3, e4, pos_lt h1 h2 h3 dj dt (dig (by omega))] at k2
  exact ⟨by omega, by omega, ⟨o, by omega, by omega, by omega⟩, by omega⟩

/-- A column of a late rectangle of `D_(t,j)` lies in no block. -/
theorem in_DT (hP : P.Good) (hS : P.NodesGood S) {t : S.N} {j : P.O} {u : P.I} {d1 d2 d3 w : ℤ} (hu : P.Act (P.T - 1) u)
    (h1 : P.Dig d2) (h2 : P.Dig d3) (h3 : P.Dig w) (h : P.xK S (Sum.inr (Sum.inr (t, j))) (P.l u) ≤ P.pos d1 d2 d3 w)
    (h' : P.pos d1 d2 d3 w < P.xK S (Sum.inr (Sum.inr (t, j))) (P.r u)) :
    d2 = P.pL j ∧ d3 = S.c t ∧ (∀ i, d1 ≠ P.pE i) ∧ w < P.M := by
  obtain ⟨o, rfl⟩ := act_last hP hu
  have l1 := hP.pL_mem o
  have l2 := hP.qL_mem o
  have h0 := hP.pqL o
  have dt := dl hP (c_mem hP hS t)
  have dj := dl hP (hP.pL_mem j)
  obtain ⟨e1, e2⟩ := sD_lat hP o le_rfl h0.le
  obtain ⟨e3, e4⟩ := sD_lat hP o h0.le le_rfl
  have k1 : P.pos (P.sD (P.pL o)).1 (P.pL j) (S.c t) (P.sD (P.pL o)).2 ≤ P.pos d1 d2 d3 w := h
  have k2 : P.pos d1 d2 d3 w < P.pos (P.sD (P.qL o)).1 (P.pL j) (S.c t) (P.sD (P.qL o)).2 := h'
  rw [e1, e2, pos_le dj dt (dl hP l1) h1 h2 h3] at k1
  rw [e3, e4, pos_lt h1 h2 h3 dj dt (dl hP l2)] at k2
  refine ⟨by omega, by omega, fun i e => ?_, by omega⟩
  exact gapE_ne hP (P.pL o) i (by omega)

/-- Outside the interior of its period, an inserted copy has only early or only late active rectangles. -/
theorem clean_act (hP : P.Good) {κ : P.Ins S} {s : ℤ} (h : s ≤ P.beta S κ ∨ P.beta S κ + P.T ≤ s + 1) {u : P.I}
    (hu : P.Act (P.st S (Sum.inr κ) s) u) : P.Act 0 u ∨ P.Act (P.T - 1) u := by
  rcases h with h | h
  · rw [st_early hP h] at hu
    exact Or.inl hu
  · rw [st_late hP h] at hu
    exact Or.inr hu

/-- At a clean moment, a column `φ_K(z)` of a base copy `K` is covered only if `K` itself covers it. -/
theorem base_free (hP : P.Good) (hS : P.NodesGood S) {i j : P.O} {z s : ℤ} (hs : P.Clean S s)
    (hz : -P.M ≤ z ∧ z ≤ P.M) (h : (P.pos (P.pE i) (P.pL j) z (2 * P.M + 1), s) ∈ (P.step S).region) :
    (z, P.st S (Sum.inl (i, j)) s) ∈ P.region := by
  have hM := hP.M_pos
  have d2 := dl hP (hP.pL_mem j)
  have d3 := dM hP hz
  have d4 : P.Dig (2 * P.M + 1) := dig (by omega)
  obtain ⟨_, k, u, h1, h2, h3⟩ := (mem_step hP hS).1 h
  rcases k with ⟨i', j'⟩ | ⟨t, i'⟩ | ⟨t, j'⟩
  · have h4 := in_B hP (lx (hP.l_mem u)) (lx (hP.r_mem u)) d2 d3 d4 h2 h3
    exact mem_region.2 ⟨u, by omega, h1⟩
  · rcases clean_act hP (hs _) h1 with h4 | h4
    · have h5 := (in_C0 hP hS h4 d2 d3 d4 h2 h3).2.2.2
      omega
    · have h5 := (in_CT hP hS h4 d2 d3 d4 h2 h3).2.2.2
      omega
  · rcases clean_act hP (hs _) h1 with h4 | h4
    · have h5 := (in_D0 hP hS h4 d2 d3 d4 h2 h3).2.2.2
      omega
    · have h5 := (in_DT hP hS h4 d2 d3 d4 h2 h3).2.2.2
      omega

/-- In the period of `C_(t,i)`, let a column with the first digit `pE i` and the third digit `ρ_t` be covered. If
it lies in no block, or in a block but not to the left of the side `ρ_t` of the base copy, then a rectangle of
`C_(t,i)` covers it. -/
theorem free_C (hP : P.Good) (hS : P.NodesGood S) {t : S.N} {i : P.O} {s d2 w : ℤ}
    (hs : P.beta S (Sum.inl (t, i)) ≤ s ∧ s < P.beta S (Sum.inl (t, i)) + P.T) (h1 : P.Dig d2) (h2 : P.Dig w)
    (hz : (∀ j, d2 ≠ P.pL j) ∨ 0 ≤ w) (h : (P.pos (P.pE i) d2 (S.rho t) w, s) ∈ (P.step S).region) :
    ∃ u, P.Act (P.st S (Sum.inr (Sum.inl (t, i))) s) u ∧
      P.xK S (Sum.inr (Sum.inl (t, i))) (P.l u) ≤ P.pos (P.pE i) d2 (S.rho t) w ∧
      P.pos (P.pE i) d2 (S.rho t) w < P.xK S (Sum.inr (Sum.inl (t, i))) (P.r u) := by
  have dt := dl hP (rho_mem hP hS t)
  obtain ⟨_, k, u, k1, k2, k3⟩ := (mem_step hP hS).1 h
  rcases k with ⟨i', j'⟩ | κ
  · exfalso
    have h4 := in_B hP (lx (hP.l_mem u)) (lx (hP.r_mem u)) h1 dt h2 k2 k3
    rw [st_base_period hP (i', j') hs.1 hs.2] at k1
    have h5 : 0 ≤ w := by
      rcases hz with hz | hz
      · exact absurd h4.2.1 (hz j')
      · exact hz
    exact run_not_right hP (hS.priv t).run k1 (by omega)
  · by_cases e : κ = Sum.inl (t, i)
    · subst e
      exact ⟨u, k1, k2, k3⟩
    · exfalso
      have h4 := clean_act hP (period_others hP e hs.1 hs.2) k1
      rcases κ with ⟨t', i'⟩ | ⟨t', j'⟩
      · have h5 : P.pE i = P.pE i' ∧ S.rho t = S.rho t' := by
          rcases h4 with h4 | h4
          · have h5 := in_C0 hP hS h4 h1 dt h2 k2 k3
            exact ⟨h5.1, h5.2.1⟩
          · have h5 := in_CT hP hS h4 h1 dt h2 k2 k3
            exact ⟨h5.1, h5.2.1⟩
        exact e (by rw [pE_inj hP h5.1, hS.rho_inj t t' h5.2])
      · have h5 : S.rho t = S.c t' := by
          rcases h4 with h4 | h4
          · exact (in_D0 hP hS h4 h1 dt h2 k2 k3).2.1
          · exact (in_DT hP hS h4 h1 dt h2 k2 k3).2.1
        exact c_ne_rho hP hS t' t h5.symm

/-- In the period of `D_(t,j)`, let a column with the second digit `pL j` and the third digit `c_t` be covered. If
it lies in no block, or in a block to the left of the side `c_t` of the base copy, then a rectangle of `D_(t,j)`
covers it. -/
theorem free_D (hP : P.Good) (hS : P.NodesGood S) {t : S.N} {j : P.O} {s d1 w : ℤ}
    (hs : P.beta S (Sum.inr (t, j)) ≤ s ∧ s < P.beta S (Sum.inr (t, j)) + P.T) (h2 : P.Dig w)
    (hz : (∀ i, d1 ≠ P.pE i) ∨ w < 0) (h : (P.pos d1 (P.pL j) (S.c t) w, s) ∈ (P.step S).region) :
    ∃ u, P.Act (P.st S (Sum.inr (Sum.inr (t, j))) s) u ∧
      P.xK S (Sum.inr (Sum.inr (t, j))) (P.l u) ≤ P.pos d1 (P.pL j) (S.c t) w ∧
      P.pos d1 (P.pL j) (S.c t) w < P.xK S (Sum.inr (Sum.inr (t, j))) (P.r u) := by
  have dt := dl hP (c_mem hP hS t)
  have h1 := dl hP (hP.pL_mem j)
  obtain ⟨_, k, u, k1, k2, k3⟩ := (mem_step hP hS).1 h
  rcases k with ⟨i', j'⟩ | κ
  · exfalso
    have h4 := in_B hP (lx (hP.l_mem u)) (lx (hP.r_mem u)) h1 dt h2 k2 k3
    rw [st_base_period hP (i', j') hs.1 hs.2] at k1
    have h5 : w < 0 := by
      rcases hz with hz | hz
      · exact absurd h4.1 (hz i')
      · exact hz
    exact run_not_left hP (hS.priv t).run k1 (by omega)
  · by_cases e : κ = Sum.inr (t, j)
    · subst e
      exact ⟨u, k1, k2, k3⟩
    · exfalso
      have h4 := clean_act hP (period_others hP e hs.1 hs.2) k1
      rcases κ with ⟨t', i'⟩ | ⟨t', j'⟩
      · have h5 : S.c t = S.rho t' := by
          rcases h4 with h4 | h4
          · exact (in_C0 hP hS h4 h1 dt h2 k2 k3).2.1
          · exact (in_CT hP hS h4 h1 dt h2 k2 k3).2.1
        exact c_ne_rho hP hS t t' h5
      · have h5 : P.pL j = P.pL j' ∧ S.c t = S.c t' := by
          rcases h4 with h4 | h4
          · have h5 := in_D0 hP hS h4 h1 dt h2 k2 k3
            exact ⟨h5.1, h5.2.1⟩
          · have h5 := in_DT hP hS h4 h1 dt h2 k2 k3
            exact ⟨h5.1, h5.2.1⟩
        exact e (by rw [pL_inj hP h5.1, hS.c_inj t t' h5.2])

/-! ## The pairs (3) of Proposition 6.6 -/

/-- The common part of `priv_C` and `priv_D`. Let `Fr` be a set of columns that only the inserted copy `κ` can
cover in its period. All columns `φ_κ(z)` shall belong to it. Let `[a, b)` be the run of a private cell of `P`. If
the columns directly to the left of `κ a` and directly to the right of `κ b` belong to `Fr`, then `[κ a, κ b)` is
the run of a private cell of `P'`. -/
theorem priv_ins_aux (hP : P.Good) (hS : P.NodesGood S) (κ : P.Ins S) (Fr : ℤ → Prop)
    (free : ∀ s z, (P.beta S κ ≤ s ∧ s < P.beta S κ + P.T) → Fr z → (z, s) ∈ (P.step S).region →
      ∃ u, P.Act (P.st S (Sum.inr κ) s) u ∧ P.xK S (Sum.inr κ) (P.l u) ≤ z ∧ z < P.xK S (Sum.inr κ) (P.r u))
    (hphi : ∀ z, -P.M ≤ z ∧ z ≤ P.M → Fr (P.phi S (Sum.inr κ) z)) {x τ a b : ℤ} (h : Priv P.region x τ a b)
    (ha : Fr (P.xK S (Sum.inr κ) a - 1)) (hb : Fr (P.xK S (Sum.inr κ) b)) :
    Priv (P.step S).region (P.phi S (Sum.inr κ) x) (P.beta S κ + τ) (P.xK S (Sum.inr κ) a) (P.xK S (Sum.inr κ) b) := by
  obtain ⟨hx, hτ⟩ := cell_mem hP h.mem
  obtain ⟨la, lb⟩ := run_mem hP h.run
  have hT := T_pos hP
  have b1 := beta_mem hP hS κ
  have hs : P.beta S κ ≤ P.beta S κ + τ ∧ P.beta S κ + τ < P.beta S κ + P.T := by omega
  have hst : P.st S (Sum.inr κ) (P.beta S κ + τ) = τ := by
    rw [st_period hs.1 hs.2]; omega
  have hs' : 0 ≤ P.beta S κ + τ ∧ P.beta S κ + τ < P.T' S := by omega
  have hab := h.run.lt
  refine ⟨⟨(xK_lt hP hS _ (lx la) (lx lb)).2 hab, ?_, fun h1 => ?_, fun h1 => ?_⟩, (xK_le_phi hP hS _ (lx la) (lx hx)).2 h.left,
    (phi_lt_xK hP hS _ (lx lb) (lx hx)).2 h.right, fun y' a' b' r r1 r2 r3 => ?_⟩
  · refine full_copy hP hS _ hs' la.1.le hab.le lb.2.le ?_
    rw [hst]
    exact h.run.mem
  · obtain ⟨u, k1, k2, k3⟩ := free _ _ hs ha h1
    rw [hst] at k1
    have k4 := (xK_lt hP hS (Sum.inr κ) (lx (hP.l_mem u)) (lx la)).1 (by omega)
    have k5 := (xK_le hP hS (Sum.inr κ) (lx la) (lx (hP.r_mem u))).1 (by omega)
    exact run_not_left hP h.run k1 ⟨k4, k5⟩
  · obtain ⟨u, k1, k2, k3⟩ := free _ _ hs hb h1
    rw [hst] at k1
    have k4 := (xK_le hP hS (Sum.inr κ) (lx (hP.l_mem u)) (lx lb)).1 k2
    have k5 := (xK_lt hP hS (Sum.inr κ) (lx lb) (lx (hP.r_mem u))).1 k3
    exact run_not_right hP h.run k1 ⟨k4, k5⟩
  · have k := transfer hP hS (Sum.inr κ) (fun s => P.beta S κ ≤ s ∧ s < P.beta S κ + P.T) (fun s z k1 k2 k3 => by
      obtain ⟨u, j1, j2, j3⟩ := free s _ k1 (hphi z k2) k3
      have j4 := (xK_le_phi hP hS (Sum.inr κ) (lx (hP.l_mem u)) k2).1 j2
      have j5 := (phi_lt_xK hP hS (Sum.inr κ) (lx (hP.r_mem u)) k2).1 j3
      exact mem_region.2 ⟨u, ⟨j4, j5⟩, j1⟩) (fun s s' σ k1 k2 => between_ins hP κ k1 k2) h hs hst r r1 r2 r3
    exact ⟨k.1, k.2.1⟩

/-- the columns to which `free_C` applies -/
def FrC (P : TPlan) (S : Nodes) (t : S.N) (i : P.O) (z : ℤ) : Prop :=
  ∃ d2 w, P.Dig d2 ∧ P.Dig w ∧ ((∀ j, d2 ≠ P.pL j) ∨ 0 ≤ w) ∧ z = P.pos (P.pE i) d2 (S.rho t) w

/-- the columns to which `free_D` applies -/
def FrD (P : TPlan) (S : Nodes) (t : S.N) (j : P.O) (z : ℤ) : Prop :=
  ∃ d1 w, P.Dig w ∧ ((∀ i, d1 ≠ P.pE i) ∨ w < 0) ∧ z = P.pos d1 (P.pL j) (S.c t) w

/-- **The pairs (3) for `C_(t,i)`.** Let `[a, b)` be the run of a private cell of `P`, and let `a` be the left
side of no late rectangle. Then the copy of `[a, b)` in `C_(t,i)` is the run of a private cell of `P'`. -/
theorem priv_C (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (i : P.O) {x τ a b : ℤ} (h : Priv P.region x τ a b)
    (ha : ∀ o, a ≠ P.pL o) : Priv (P.step S).region (P.phi S (Sum.inr (Sum.inl (t, i))) x) (P.beta S (Sum.inl (t, i)) + τ)
      (P.xK S (Sum.inr (Sum.inl (t, i))) a) (P.xK S (Sum.inr (Sum.inl (t, i))) b) := by
  obtain ⟨la, lb⟩ := run_mem hP h.run
  have hM := hP.M_pos
  refine priv_ins_aux hP hS (Sum.inl (t, i)) (P.FrC S t i) (fun s z k1 ⟨d2, w, k2, k3, k4, k5⟩ k6 => ?_) (fun z hz => ?_) h ?_ ?_
  · subst k5
    exact free_C hP hS k1 k2 k3 k4 k6
  · have h1 := cC_mem hP hz
    refine ⟨(P.cC z).1, (P.cC z).2, dM hP h1.1, dM2 h1.2, ?_, rfl⟩
    rcases cC_cases (P := P) z with ⟨o, k1, k2, k3⟩ | ⟨_, k2, _⟩
    · exact Or.inr (by omega)
    · exact Or.inl fun j => by rw [k2]; exact gapL_ne hP z j
  · have h1 := sC_mem hP (lx la)
    refine ⟨(P.sC a).1, (P.sC a).2 - 1, dM hP h1.1, dig (by omega), ?_, P.pos_sub_one _ _ _ _⟩
    rcases sC_cases (P := P) a with ⟨o, k1, k2, k3⟩ | ⟨_, k2, _⟩
    · have k4 := ha o
      exact Or.inr (by omega)
    · exact Or.inl fun j => by rw [k2]; exact gapL_ne hP a j
  · have h1 := sC_mem hP (lx lb)
    refine ⟨(P.sC b).1, (P.sC b).2, dM hP h1.1, dM2 h1.2, ?_, rfl⟩
    rcases sC_cases (P := P) b with ⟨o, k1, k2, k3⟩ | ⟨_, k2, _⟩
    · obtain ⟨v, _, e⟩ := run_right h.run
      have k4 : P.pL o ≠ P.r v := hP.sides (P.lat o) v
      exact Or.inr (by omega)
    · exact Or.inl fun j => by rw [k2]; exact gapL_ne hP b j

/-- **The pairs (3) for `D_(t,j)`.** The same if `b` is the right side of no early rectangle. -/
theorem priv_D (hP : P.Good) (hS : P.NodesGood S) (t : S.N) (j : P.O) {x τ a b : ℤ} (h : Priv P.region x τ a b)
    (hb : ∀ o, b ≠ P.qE o) : Priv (P.step S).region (P.phi S (Sum.inr (Sum.inr (t, j))) x) (P.beta S (Sum.inr (t, j)) + τ)
      (P.xK S (Sum.inr (Sum.inr (t, j))) a) (P.xK S (Sum.inr (Sum.inr (t, j))) b) := by
  obtain ⟨la, lb⟩ := run_mem hP h.run
  have hM := hP.M_pos
  refine priv_ins_aux hP hS (Sum.inr (t, j)) (P.FrD S t j) (fun s z k1 ⟨d1, w, k3, k4, k5⟩ k6 => ?_) (fun z hz => ?_) h ?_ ?_
  · subst k5
    exact free_D hP hS k1 k3 k4 k6
  · have h1 := cD_mem hP hz
    refine ⟨(P.cD z).1, (P.cD z).2, dM2 h1.2, ?_, rfl⟩
    rcases cD_cases (P := P) z with ⟨o, k1, k2, k3⟩ | ⟨_, k2, _⟩
    · exact Or.inr (by omega)
    · exact Or.inl fun i => by rw [k2]; exact gapE_ne hP z i
  · have h1 := sD_mem hP (lx la)
    refine ⟨(P.sD a).1, (P.sD a).2 - 1, dig (by omega), ?_, P.pos_sub_one _ _ _ _⟩
    rcases sD_cases (P := P) a with ⟨o, k1, k2, k3⟩ | ⟨_, k2, _⟩
    · obtain ⟨v, _, e⟩ := run_left h.run
      have k4 : P.l v ≠ P.qE o := hP.sides v (P.ear o)
      exact Or.inr (by omega)
    · exact Or.inl fun i => by rw [k2]; exact gapE_ne hP a i
  · have h1 := sD_mem hP (lx lb)
    refine ⟨(P.sD b).1, (P.sD b).2, dM2 h1.2, ?_, rfl⟩
    rcases sD_cases (P := P) b with ⟨o, k1, k2, k3⟩ | ⟨_, k2, _⟩
    · have k4 := hb o
      exact Or.inr (by omega)
    · exact Or.inl fun i => by rw [k2]; exact gapE_ne hP b i

end RectangleCovers.TPlan
