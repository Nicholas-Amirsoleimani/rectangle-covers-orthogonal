module

public import RectangleCovers.DelPlace

/-! # The states of the copies, and the active rectangles of `P'`

This belongs to Section 6.5 ("States of the copies" and "Active rectangles"). The period of the inserted copy `κ`
consists of the moments `s` with `beta κ ≤ s < beta κ + T`. In its period the copy passes through all states
`0, ..., T - 1` of `P`, each one once. A moment is `Clean` if it does not lie in the interior of a period. This is
what the paper calls clean for a base copy. At a clean moment only early or only late rectangles of an inserted
copy are active. A moment is clean for an inserted copy if it belongs to its period; this has no name here. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.TPlan
variable {P : TPlan} {S : Nodes}

/-! ## The first and the last state -/

/-- In state `0` only early rectangles are active. -/
theorem act_first (hP : P.Good) {i : P.I} (h : P.Act 0 i) : ∃ o, P.ear o = i := by
  have h1 : P.s i ≤ 0 ∧ 0 < P.e i := h
  have h2 := hP.s0 i
  exact hP.ear_of i (by omega)

/-- In state `T - 1` only late rectangles are active. -/
theorem act_last (hP : P.Good) {i : P.I} (h : P.Act (P.T - 1) i) : ∃ o, P.lat o = i := by
  have h1 : P.s i ≤ P.T - 1 ∧ P.T - 1 < P.e i := h
  have h2 := hP.eT i
  exact hP.lat_of i (by omega)

/-- In state `0` all early rectangles are active. -/
theorem act_ear (hP : P.Good) (o : P.O) : P.Act 0 (P.ear o) := by
  have h1 := hP.s_ear o
  have h2 := hP.se (P.ear o)
  show P.s (P.ear o) ≤ 0 ∧ 0 < P.e (P.ear o)
  omega

/-- In state `T - 1` all late rectangles are active. -/
theorem act_lat (hP : P.Good) (o : P.O) : P.Act (P.T - 1) (P.lat o) := by
  have h1 := hP.e_lat o
  have h2 := hP.se (P.lat o)
  show P.s (P.lat o) ≤ P.T - 1 ∧ P.T - 1 < P.e (P.lat o)
  omega

/-- The start of a rectangle lies in `[0, T)`. -/
theorem s_mem (hP : P.Good) (i : P.I) : 0 ≤ P.s i ∧ P.s i < P.T := ⟨hP.s0 i, (hP.se i).trans_le (hP.eT i)⟩
/-- The end of a rectangle lies in `(0, T]`. -/
theorem e_mem (hP : P.Good) (i : P.I) : 0 < P.e i ∧ P.e i ≤ P.T := ⟨(hP.s0 i).trans_lt (hP.se i), hP.eT i⟩

theorem T_pos (hP : P.Good) : 0 < P.T := by
  obtain ⟨o⟩ := hP.neO
  have h1 := s_mem hP (P.ear o)
  omega

/-! ## The periods -/

theorem W_pos (hP : P.Good) : 0 < P.W S := by
  have h1 : (0 : ℤ) ≤ (Fintype.card (S.N × P.O) : ℤ) := Int.natCast_nonneg _
  exact mul_pos (T_pos hP) (by omega)

theorem mulW (hP : P.Good) {x y : ℤ} (h : x ≤ y) : x * P.W S ≤ y * P.W S :=
  mul_le_mul_of_nonneg_right h (W_pos hP).le

theorem num_lt (κ : P.Ins S) : ((P.num S κ : ℕ) : ℤ) + 1 ≤ 2 * (Fintype.card (S.N × P.O) : ℤ) := by
  rcases κ with x | x
  · have h1 : P.num S (Sum.inl x) = (Fintype.equivFin (S.N × P.O) x : ℕ) := rfl
    have h2 := (Fintype.equivFin (S.N × P.O) x).isLt
    rw [h1]
    omega
  · have h1 : P.num S (Sum.inr x) = Fintype.card (S.N × P.O) + (Fintype.equivFin (S.N × P.O) x : ℕ) := rfl
    have h2 := (Fintype.equivFin (S.N × P.O) x).isLt
    rw [h1]
    push_cast
    omega

/-- Different inserted copies have different numbers. -/
theorem num_inj {κ κ' : P.Ins S} (h : P.num S κ = P.num S κ') : κ = κ' := by
  have k1 : ∀ x, P.num S (Sum.inl x) = (Fintype.equivFin (S.N × P.O) x : ℕ) := fun _ => rfl
  have k2 : ∀ x, P.num S (Sum.inr x) = Fintype.card (S.N × P.O) + (Fintype.equivFin (S.N × P.O) x : ℕ) := fun _ => rfl
  rcases κ with x | x <;> rcases κ' with x' | x'
  · rw [k1, k1] at h
    rw [(Fintype.equivFin (S.N × P.O)).injective (Fin.ext h)]
  · have h2 := (Fintype.equivFin (S.N × P.O) x).isLt
    rw [k1, k2] at h
    omega
  · have h2 := (Fintype.equivFin (S.N × P.O) x').isLt
    rw [k1, k2] at h
    omega
  · rw [k2, k2] at h
    rw [(Fintype.equivFin (S.N × P.O)).injective (Fin.ext (Nat.add_left_cancel h))]

/-- The period of an inserted copy lies inside the time in which the base copies are in its state `tauI κ`. -/
theorem beta_base (hP : P.Good) (κ : P.Ins S) :
    (P.tauI S κ + 1) * P.W S + P.T ≤ P.beta S κ ∧ P.beta S κ + 2 * P.T ≤ (P.tauI S κ + 2) * P.W S := by
  have hT := T_pos hP
  have h0 : (0 : ℤ) ≤ (P.num S κ : ℤ) := Int.natCast_nonneg _
  have h1 : P.T * 1 ≤ P.T * ((P.num S κ : ℤ) + 1) := mul_le_mul_of_nonneg_left (by omega) hT.le
  have h2 : P.T * ((P.num S κ : ℤ) + 1 + 2) ≤ P.T * (2 * (Fintype.card (S.N × P.O) : ℤ) + 2) :=
    mul_le_mul_of_nonneg_left (by have := num_lt κ; omega) hT.le
  have e1 : P.T * ((P.num S κ : ℤ) + 1 + 2) = P.T * ((P.num S κ : ℤ) + 1) + 2 * P.T := by ring
  have e2 : (P.tauI S κ + 2) * P.W S = (P.tauI S κ + 1) * P.W S + P.W S := by ring
  have e3 : P.W S = P.T * (2 * (Fintype.card (S.N × P.O) : ℤ) + 2) := rfl
  have e4 : P.beta S κ = (P.tauI S κ + 1) * P.W S + P.T * ((P.num S κ : ℤ) + 1) := rfl
  constructor
  · rw [e4]; linarith
  · rw [e2, e4]; linarith

/-- If two inserted copies run in the same state of the base copies, the one with the smaller number runs first. -/
theorem beta_num (hP : P.Good) {κ κ' : P.Ins S} (h : P.tauI S κ = P.tauI S κ') (h' : P.num S κ < P.num S κ') :
    P.beta S κ + P.T ≤ P.beta S κ' := by
  have hT := T_pos hP
  have h1 : P.T * ((P.num S κ : ℤ) + 1 + 1) ≤ P.T * ((P.num S κ' : ℤ) + 1) :=
    mul_le_mul_of_nonneg_left (by omega) hT.le
  have e1 : P.T * ((P.num S κ : ℤ) + 1 + 1) = P.T * ((P.num S κ : ℤ) + 1) + P.T := by ring
  have e3 : P.beta S κ = (P.tauI S κ + 1) * P.W S + P.T * ((P.num S κ : ℤ) + 1) := rfl
  have e4 : P.beta S κ' = (P.tauI S κ' + 1) * P.W S + P.T * ((P.num S κ' : ℤ) + 1) := rfl
  rw [e3, e4, h]
  linarith

/-- The periods of different inserted copies are disjoint. -/
theorem beta_sep (hP : P.Good) {κ κ' : P.Ins S} (h : κ ≠ κ') :
    P.beta S κ + P.T ≤ P.beta S κ' ∨ P.beta S κ' + P.T ≤ P.beta S κ := by
  have hT := T_pos hP
  have b1 := beta_base hP κ
  have b2 := beta_base hP κ'
  rcases lt_trichotomy (P.tauI S κ) (P.tauI S κ') with h1 | h1 | h1
  · have h2 := mulW (S := S) hP (show P.tauI S κ + 2 ≤ P.tauI S κ' + 1 by omega)
    omega
  · rcases lt_trichotomy (P.num S κ) (P.num S κ') with h2 | h2 | h2
    · exact Or.inl (beta_num hP h1 h2)
    · exact absurd (num_inj h2) h
    · exact Or.inr (beta_num hP h1.symm h2)
  · have h2 := mulW (S := S) hP (show P.tauI S κ' + 2 ≤ P.tauI S κ + 1 by omega)
    omega

/-- `C_(t,i)` runs before `D_(t,j)`. -/
theorem beta_CD (hP : P.Good) (t : S.N) (i j : P.O) :
    P.beta S (Sum.inl (t, i)) + P.T ≤ P.beta S (Sum.inr (t, j)) := by
  refine beta_num hP rfl ?_
  have h1 := (Fintype.equivFin (S.N × P.O) (t, i)).isLt
  show (Fintype.equivFin (S.N × P.O) (t, i) : ℕ) < Fintype.card (S.N × P.O) + (Fintype.equivFin (S.N × P.O) (t, j) : ℕ)
  omega

theorem tauI_mem (hP : P.Good) (hS : P.NodesGood S) (κ : P.Ins S) : 0 ≤ P.tauI S κ ∧ P.tauI S κ < P.T := by
  rcases κ with ⟨t, i⟩ | ⟨t, j⟩
  · exact tau_mem hP hS t
  · exact tau_mem hP hS t

/-- All periods lie between the moments `0` and `T'`. -/
theorem beta_mem (hP : P.Good) (hS : P.NodesGood S) (κ : P.Ins S) :
    0 < P.beta S κ ∧ P.beta S κ + 2 * P.T ≤ (P.T + 1) * P.W S ∧ (P.T + 1) * P.W S < P.T' S := by
  have hW := W_pos (S := S) hP
  have hT := T_pos hP
  have h1 := tauI_mem hP hS κ
  have h2 := beta_base hP κ
  have h3 := mulW (S := S) hP (show 0 ≤ P.tauI S κ + 1 by omega)
  have h4 := mulW (S := S) hP (show P.tauI S κ + 2 ≤ P.T + 1 by omega)
  have e : P.T' S = (P.T + 1) * P.W S + P.W S := by unfold T'; ring
  rw [zero_mul] at h3
  omega

/-! ## The events of the copies -/

theorem tK_base (x : P.O × P.O) (y : ℤ) : P.tK S (Sum.inl x) y = (y + 1) * P.W S := rfl

/-- The events of an inserted copy: `0` happens at the moment `0`, `T` at the last moment `T'`, and any other `y`
at the moment `beta κ + y`. -/
theorem tK_ins (κ : P.Ins S) {y : ℤ} (hy : 0 ≤ y ∧ y ≤ P.T) :
    (y = 0 ∧ P.tK S (Sum.inr κ) y = 0) ∨ (0 < y ∧ y = P.T ∧ P.tK S (Sum.inr κ) y = P.T' S) ∨
      (0 < y ∧ y < P.T ∧ P.tK S (Sum.inr κ) y = P.beta S κ + y) := by
  have e : P.tK S (Sum.inr κ) y = if y ≤ 0 then 0 else if P.T ≤ y then P.T' S else P.beta S κ + y := rfl
  rw [e]
  split_ifs with h1 h2
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)

theorem tK_mem (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {y : ℤ} (hy : 0 ≤ y ∧ y ≤ P.T) :
    0 ≤ P.tK S k y ∧ P.tK S k y ≤ P.T' S := by
  have hW := W_pos (S := S) hP
  have hT := T_pos hP
  have e : P.T' S = (P.T + 1) * P.W S + P.W S := by unfold T'; ring
  rcases k with x | κ
  · have h1 := mulW (S := S) hP (show 0 ≤ y + 1 by omega)
    have h2 := mulW (S := S) hP (show y + 1 ≤ P.T + 1 by omega)
    rw [zero_mul] at h1
    rw [tK_base]
    omega
  · have h1 := beta_mem hP hS κ
    rcases tK_ins κ hy with h | h | h <;> omega

/-- Only events `0` of inserted copies happen at the moment `0`, and only events `T` of inserted copies at the
moment `T'`. -/
theorem tK_ends (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {y : ℤ} (hy : 0 ≤ y ∧ y ≤ P.T) :
    (P.tK S k y = 0 → y = 0 ∧ ∃ κ, k = Sum.inr κ) ∧ (P.tK S k y = P.T' S → y = P.T ∧ ∃ κ, k = Sum.inr κ) := by
  have hW := W_pos (S := S) hP
  have hT := T_pos hP
  have e : P.T' S = (P.T + 1) * P.W S + P.W S := by unfold T'; ring
  rcases k with x | κ
  · have h1 := mulW (S := S) hP (show 1 ≤ y + 1 by omega)
    have h2 := mulW (S := S) hP (show y + 1 ≤ P.T + 1 by omega)
    rw [one_mul] at h1
    rw [tK_base]
    constructor
    · intro h; omega
    · intro h; omega
  · have h1 := beta_mem hP hS κ
    have h2 := tK_ins κ hy
    constructor
    · intro h; exact ⟨by omega, κ, rfl⟩
    · intro h; exact ⟨by omega, κ, rfl⟩

/-- Every copy keeps the order of the events. -/
theorem tK_lt (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) {y z : ℤ} (hy : 0 ≤ y) (hyz : y < z) (hz : z ≤ P.T) :
    P.tK S k y < P.tK S k z := by
  have hW := W_pos (S := S) hP
  have hT := T_pos hP
  rcases k with x | κ
  · have h1 := mulW (S := S) hP (show y + 1 + 1 ≤ z + 1 by omega)
    have h2 : (y + 1 + 1) * P.W S = (y + 1) * P.W S + P.W S := by ring
    rw [tK_base, tK_base]
    omega
  · have h1 := beta_mem hP hS κ
    have h2 := tK_ins κ (y := y) (by omega)
    have h3 := tK_ins κ (y := z) (by omega)
    omega

/-- **Events that happen at the same moment are copies of the same event of `P`.** -/
theorem tK_inj (hP : P.Good) (hS : P.NodesGood S) {k k' : P.Copy S} {y z : ℤ} (hy : 0 ≤ y ∧ y ≤ P.T) (hz : 0 ≤ z ∧ z ≤ P.T)
    (h : P.tK S k y = P.tK S k' z) : y = z := by
  have hW := W_pos (S := S) hP
  have hT := T_pos hP
  have e : P.T' S = (P.T + 1) * P.W S + P.W S := by unfold T'; ring
  -- first an event of a base copy and an event of an inserted copy: this is impossible
  have key : ∀ (x : P.O × P.O) (κ : P.Ins S) (y z : ℤ), 0 ≤ y ∧ y ≤ P.T → 0 ≤ z ∧ z ≤ P.T →
      P.tK S (Sum.inl x) y = P.tK S (Sum.inr κ) z → False := by
    intro x κ y z hy hz h
    have h1 := beta_mem hP hS κ
    have h2 := beta_base hP κ
    have h3 := tK_ins κ hz
    have h4 := mulW (S := S) hP (show 1 ≤ y + 1 by omega)
    have h5 := mulW (S := S) hP (show y + 1 ≤ P.T + 1 by omega)
    rw [one_mul] at h4
    rw [tK_base] at h
    rcases le_or_gt (y + 1) (P.tauI S κ + 1) with h6 | h6
    · have h7 := mulW (S := S) hP h6
      omega
    · have h7 := mulW (S := S) hP (show P.tauI S κ + 2 ≤ y + 1 by omega)
      omega
  rcases k with x | κ <;> rcases k' with x' | κ'
  · rw [tK_base, tK_base] at h
    rcases lt_trichotomy y z with h1 | h1 | h1
    · have h2 := tK_lt hP hS (Sum.inl x) hy.1 h1 hz.2
      rw [tK_base, tK_base] at h2
      omega
    · exact h1
    · have h2 := tK_lt hP hS (Sum.inl x) hz.1 h1 hy.2
      rw [tK_base, tK_base] at h2
      omega
  · exact (key x κ' y z hy hz h).elim
  · exact (key x' κ z y hz hy h.symm).elim
  · have h1 := beta_mem hP hS κ
    have h2 := beta_mem hP hS κ'
    have h3 := tK_ins κ hy
    have h4 := tK_ins κ' hz
    rcases eq_or_ne κ κ' with h5 | h5
    · subst h5
      omega
    · have h6 := beta_sep hP h5
      omega

/-! ## States -/

/-- A base copy is in state `y` or a later one if and only if the event `y` has happened in it. -/
theorem st_base_le (hP : P.Good) (x : P.O × P.O) (y s : ℤ) : y ≤ P.st S (Sum.inl x) s ↔ (y + 1) * P.W S ≤ s := by
  have h1 : P.st S (Sum.inl x) s = s / P.W S - 1 := rfl
  have h2 := Int.le_ediv_iff_mul_le (a := y + 1) (b := s) (W_pos (S := S) hP)
  rw [h1, ← h2]
  omega

/-- the moments at which a base copy is in a given state -/
theorem st_base (hP : P.Good) (x : P.O × P.O) (s : ℤ) :
    (P.st S (Sum.inl x) s + 1) * P.W S ≤ s ∧ s < (P.st S (Sum.inl x) s + 2) * P.W S := by
  refine ⟨(st_base_le hP x _ s).1 le_rfl, ?_⟩
  by_contra h
  have h1 := (st_base_le (S := S) hP x (P.st S (Sum.inl x) s + 1) s).2 (by
    have e : P.st S (Sum.inl x) s + 1 + 1 = P.st S (Sum.inl x) s + 2 := by omega
    rw [e]
    exact not_lt.1 h)
  omega

theorem st_base_eq (hP : P.Good) (x : P.O × P.O) {y s : ℤ} (h1 : (y + 1) * P.W S ≤ s) (h2 : s < (y + 2) * P.W S) :
    P.st S (Sum.inl x) s = y := by
  have h3 := (st_base_le hP x y s).2 h1
  have h4 : ¬ y + 1 ≤ P.st S (Sum.inl x) s := by
    rw [st_base_le hP]
    have e : y + 1 + 1 = y + 2 := by omega
    rw [e]
    exact not_le.2 h2
  omega

theorem st_ins (κ : P.Ins S) (s : ℤ) : P.st S (Sum.inr κ) s = max 0 (min (P.T - 1) (s - P.beta S κ)) := rfl

/-- **The active rectangles of `P'`.** The rectangle `i` of the copy `k` is active at the moment `s` if and only
if `i` is active in the state in which this copy is at the moment `s`. -/
theorem act_step (hP : P.Good) (hS : P.NodesGood S) (k : P.Copy S) (i : P.I) {s : ℤ} (hs : 0 ≤ s ∧ s < P.T' S) :
    (P.step S).Act s (P.nI S k i) ↔ P.Act (P.st S k s) i := by
  show P.tK S k (P.s i) ≤ s ∧ s < P.tK S k (P.e i) ↔ P.s i ≤ P.st S k s ∧ P.st S k s < P.e i
  have h1 := s_mem hP i
  have h2 := e_mem hP i
  have hT := T_pos hP
  rcases k with x | κ
  · rw [tK_base, tK_base, ← st_base_le hP x, ← not_le (a := P.e i), st_base_le hP x (P.e i), not_le]
  · have h3 := tK_ins κ (y := P.s i) (by omega)
    have h4 := tK_ins κ (y := P.e i) (by omega)
    rw [st_ins]
    omega

/-- the cells of the region of `P'` -/
theorem mem_step (hP : P.Good) (hS : P.NodesGood S) {z s : ℤ} : (z, s) ∈ (P.step S).region ↔ (0 ≤ s ∧ s < P.T' S) ∧
    ∃ k i, P.Act (P.st S k s) i ∧ P.xK S k (P.l i) ≤ z ∧ z < P.xK S k (P.r i) := by
  rw [mem_region]
  constructor
  · rintro ⟨⟨k, i⟩, h1, h2⟩
    have h3 : P.tK S k (P.s i) ≤ s ∧ s < P.tK S k (P.e i) := h2
    have h4 := tK_mem hP hS k (y := P.s i) (by have := s_mem hP i; omega)
    have h5 := tK_mem hP hS k (y := P.e i) (by have := e_mem hP i; omega)
    have h6 : 0 ≤ s ∧ s < P.T' S := by omega
    exact ⟨h6, k, i, (act_step hP hS k i h6).1 h2, h1⟩
  · rintro ⟨h1, k, i, h2, h3⟩
    exact ⟨P.nI S k i, h3, (act_step hP hS k i h1).2 h2⟩

/-! ## Clean moments -/

/-- The moment `s` does not lie in the interior of the period of any inserted copy. -/
def Clean (P : TPlan) (S : Nodes) (s : ℤ) : Prop := ∀ κ : P.Ins S, s ≤ P.beta S κ ∨ P.beta S κ + P.T ≤ s + 1

/-- Before its period and at its first moment, an inserted copy is in state `0`. -/
theorem st_early (hP : P.Good) {κ : P.Ins S} {s : ℤ} (h : s ≤ P.beta S κ) : P.st S (Sum.inr κ) s = 0 := by
  have hT := T_pos hP
  rw [st_ins]; omega

/-- At the last moment of its period and later, an inserted copy is in state `T - 1`. -/
theorem st_late (hP : P.Good) {κ : P.Ins S} {s : ℤ} (h : P.beta S κ + P.T ≤ s + 1) :
    P.st S (Sum.inr κ) s = P.T - 1 := by
  have hT := T_pos hP
  rw [st_ins]; omega

/-- In its period, an inserted copy passes through all states, one after the other. -/
theorem st_period {κ : P.Ins S} {s : ℤ} (h : P.beta S κ ≤ s) (h' : s < P.beta S κ + P.T) :
    P.st S (Sum.inr κ) s = s - P.beta S κ := by
  rw [st_ins]; omega

theorem st_ins_mem (hP : P.Good) (κ : P.Ins S) (s : ℤ) :
    0 ≤ P.st S (Sum.inr κ) s ∧ P.st S (Sum.inr κ) s < P.T := by
  have hT := T_pos hP
  rw [st_ins]; omega

/-- In the period of the inserted copy `κ`, all base copies are in state `tauI κ`. -/
theorem st_base_period (hP : P.Good) (x : P.O × P.O) {κ : P.Ins S} {s : ℤ} (h : P.beta S κ ≤ s)
    (h' : s < P.beta S κ + P.T) : P.st S (Sum.inl x) s = P.tauI S κ := by
  have h1 := beta_base hP κ
  have hT := T_pos hP
  exact st_base_eq hP x (by omega) (by omega)

/-- At a moment in the period of `κ`, no other inserted copy is in the interior of its period. -/
theorem period_others (hP : P.Good) {κ κ' : P.Ins S} (hκ : κ' ≠ κ) {s : ℤ} (h : P.beta S κ ≤ s)
    (h' : s < P.beta S κ + P.T) : s ≤ P.beta S κ' ∨ P.beta S κ' + P.T ≤ s + 1 := by
  have h1 := beta_sep hP hκ
  omega

/-- The first moment of a period is clean. -/
theorem clean_first (hP : P.Good) (κ : P.Ins S) : P.Clean S (P.beta S κ) := by
  intro κ'
  have hT := T_pos hP
  rcases eq_or_ne κ' κ with h | h
  · subst h; omega
  · exact period_others hP h (by omega) (by omega)

/-- The last moment of a period is clean. -/
theorem clean_last (hP : P.Good) (κ : P.Ins S) : P.Clean S (P.beta S κ + P.T - 1) := by
  intro κ'
  have hT := T_pos hP
  rcases eq_or_ne κ' κ with h | h
  · subst h; omega
  · exact period_others hP h (by omega) (by omega)

/-- At the moment of the event `y` of the base copies, the inserted copies with `tauI κ < y` have run, and the
other ones have not begun. -/
theorem after_event (hP : P.Good) (κ : P.Ins S) (y : ℤ) :
    (P.tauI S κ < y → P.beta S κ + P.T ≤ (y + 1) * P.W S) ∧ (y ≤ P.tauI S κ → (y + 1) * P.W S ≤ P.beta S κ) := by
  have h1 := beta_base hP κ
  have hT := T_pos hP
  constructor
  · intro h
    have h2 := mulW (S := S) hP (show P.tauI S κ + 2 ≤ y + 1 by omega)
    omega
  · intro h
    have h2 := mulW (S := S) hP (show y + 1 ≤ P.tauI S κ + 1 by omega)
    omega

/-- This moment is clean. -/
theorem clean_event (hP : P.Good) (y : ℤ) : P.Clean S ((y + 1) * P.W S) := by
  intro κ
  have h := after_event hP κ y
  rcases lt_or_ge (P.tauI S κ) y with h1 | h1
  · have := h.1 h1; omega
  · exact Or.inl (h.2 h1)

/-- At this moment the base copies are in state `y`. -/
theorem st_event (hP : P.Good) (x : P.O × P.O) (y : ℤ) : P.st S (Sum.inl x) ((y + 1) * P.W S) = y := by
  have hW := W_pos (S := S) hP
  have h1 : (y + 2) * P.W S = (y + 1) * P.W S + P.W S := by ring
  exact st_base_eq hP x le_rfl (by omega)

/-- (6.4) for a base copy: let `s` be clean. Every state from the one at the moment `s` to the one at the moment
`s'` is the state of the copy at some clean moment from `s` to `s'`. -/
theorem between_base (hP : P.Good) (x : P.O × P.O) {s s' σ : ℤ} (hs : P.Clean S s)
    (h : σ ∈ Finset.uIcc (P.st S (Sum.inl x) s) (P.st S (Sum.inl x) s')) :
    ∃ s'' ∈ Finset.uIcc s s', P.Clean S s'' ∧ P.st S (Sum.inl x) s'' = σ := by
  have hW := W_pos (S := S) hP
  have hT := T_pos hP
  have h0 := Finset.mem_uIcc'.1 h
  have b1 := st_base (S := S) hP x s
  have b2 := st_base (S := S) hP x s'
  rcases lt_trichotomy σ (P.st S (Sum.inl x) s) with h1 | h1 | h1
  · -- `s'` comes before `s`: take the last moment of the state
    have e1 : (σ + 2) * P.W S = (σ + 1) * P.W S + P.W S := by ring
    have h2 := mulW (S := S) hP (show σ + 2 ≤ P.st S (Sum.inl x) s + 1 by omega)
    have h3 := mulW (S := S) hP (show P.st S (Sum.inl x) s' + 2 ≤ σ + 2 by omega)
    refine ⟨(σ + 2) * P.W S - 1, Finset.mem_uIcc'.2 (by omega), fun κ => ?_, st_base_eq hP x (by omega) (by omega)⟩
    have h4 := beta_base hP κ
    rcases le_or_gt (P.tauI S κ) σ with h5 | h5
    · have h6 := mulW (S := S) hP (show P.tauI S κ + 2 ≤ σ + 2 by omega)
      omega
    · have h6 := mulW (S := S) hP (show σ + 2 ≤ P.tauI S κ + 1 by omega)
      omega
  · exact ⟨s, Finset.left_mem_uIcc, hs, h1.symm⟩
  · have h2 := mulW (S := S) hP (show σ + 1 ≤ P.st S (Sum.inl x) s' + 1 by omega)
    have h3 := mulW (S := S) hP (show P.st S (Sum.inl x) s + 2 ≤ σ + 1 by omega)
    exact ⟨(σ + 1) * P.W S, Finset.mem_uIcc'.2 (by omega), clean_event hP σ, st_event hP x σ⟩

/-- (6.4) for an inserted copy, with the moments of its period as the clean ones. -/
theorem between_ins (hP : P.Good) (κ : P.Ins S) {s s' σ : ℤ} (hs : P.beta S κ ≤ s ∧ s < P.beta S κ + P.T)
    (h : σ ∈ Finset.uIcc (P.st S (Sum.inr κ) s) (P.st S (Sum.inr κ) s')) :
    ∃ s'' ∈ Finset.uIcc s s', (P.beta S κ ≤ s'' ∧ s'' < P.beta S κ + P.T) ∧ P.st S (Sum.inr κ) s'' = σ := by
  have hT := T_pos hP
  have h0 := Finset.mem_uIcc'.1 h
  rw [st_ins, st_ins] at h0
  refine ⟨P.beta S κ + σ, Finset.mem_uIcc'.2 (by omega), by omega, ?_⟩
  rw [st_ins]
  omega

end RectangleCovers.TPlan
