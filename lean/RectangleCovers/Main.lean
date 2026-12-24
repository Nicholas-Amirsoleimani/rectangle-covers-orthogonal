module

public import RectangleCovers.Region
public import RectangleCovers.Start
public import RectangleCovers.StepCount
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Theorem 1.1, from Proposition 3.3

This follows the proof at the end of Section 3. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- All plans `P₀, P₁, P₂, ...` are admissible. -/
theorem plans_good (m : ℕ) : (plans m).Good := by
  induction m with
  | zero => exact start_good
  | succ m ih => exact ih.step

/-! ## The numbers of rectangles, nodes, open rectangles and runs -/

/-- `k = 2 N`, `N = (m + 1) A` and `k ≤ 2^(2^m)` for the plan `P_m` -/
theorem plans_numbers (m : ℕ) :
    Fintype.card (plans m).I = 2 * Fintype.card (plans m).N ∧
    Fintype.card (plans m).N = (m + 1) * Fintype.card (plans m).O ∧
    Fintype.card (plans m).I ≤ 2 ^ 2 ^ m := by
  induction m with
  | zero =>
    have h1 : Fintype.card (plans 0).I = 2 := start_card_I
    have h2 : Fintype.card (plans 0).N = 1 := start_card_N
    have h3 : Fintype.card (plans 0).O = 1 := start_card_O
    have h4 : (2 : ℕ) ^ 2 ^ 0 = 2 := rfl
    rw [h1, h2, h3, h4]
    omega
  | succ m ih =>
    obtain ⟨e1, e2, e3⟩ := ih
    have h1 : Fintype.card (plans (m + 1)).I
        = (Fintype.card (plans m).O + Fintype.card (plans m).N) * Fintype.card (plans m).I := (plans m).card_step_I
    have h2 : Fintype.card (plans (m + 1)).N
        = (Fintype.card (plans m).O + Fintype.card (plans m).N) * Fintype.card (plans m).N := (plans m).card_step_N
    have h3 : Fintype.card (plans (m + 1)).O
        = Fintype.card (plans m).N * Fintype.card (plans m).O := (plans m).card_step_O
    rw [h1, h2, h3]
    generalize Fintype.card (plans m).I = k at *
    generalize Fintype.card (plans m).N = n at *
    generalize Fintype.card (plans m).O = a at *
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; ring
    · rw [e2]; ring
    · have h4 : a ≤ n := by rw [e2]; exact Nat.le_mul_of_pos_left a (Nat.succ_pos m)
      have h5 : a + n ≤ k := by omega
      have h6 : (2 : ℕ) ^ 2 ^ (m + 1) = 2 ^ 2 ^ m * 2 ^ 2 ^ m := by
        rw [← pow_add, pow_succ, mul_two]
      rw [h6]
      exact Nat.mul_le_mul (h5.trans e3) e3

theorem H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℚ) + 1) := Finset.sum_range_succ _ n

/-- `|D(P_m)| ≥ (2 + H (m + 1)) N` -/
theorem plans_runs (m : ℕ) :
    (2 + H (m + 1)) * (Fintype.card (plans m).N : ℚ) ≤ ((plans m).D.card : ℚ) := by
  induction m with
  | zero =>
    have h1 : Fintype.card (plans 0).N = 1 := start_card_N
    have h2 : 3 ≤ (plans 0).D.card := start_card_D
    have h3 : (3 : ℚ) ≤ ((plans 0).D.card : ℚ) := by exact_mod_cast h2
    have h4 : H (0 + 1) = 1 := by
      rw [H_succ]
      have h5 : H 0 = 0 := Finset.sum_range_zero _
      rw [h5]; norm_num
    rw [h1, h4]
    have h6 : (2 + 1 : ℚ) * ((1 : ℕ) : ℚ) = 3 := by norm_num
    rw [h6]; exact h3
  | succ m ih =>
    have e2 := (plans_numbers m).2.1
    have h2 : Fintype.card (plans (m + 1)).N
        = (Fintype.card (plans m).O + Fintype.card (plans m).N) * Fintype.card (plans m).N := (plans m).card_step_N
    have h3 : (Fintype.card (plans m).O + Fintype.card (plans m).N) * (plans m).D.card
        + Fintype.card (plans m).N * Fintype.card (plans m).O ≤ (plans (m + 1)).D.card := Plan.card_D_step (plans_good m)
    rw [h2, H_succ (m + 1)]
    generalize (plans (m + 1)).D.card = d' at *
    generalize (plans m).D.card = d at *
    generalize Fintype.card (plans m).N = n at *
    generalize Fintype.card (plans m).O = a at *
    generalize H (m + 1) = h at *
    have h4 : ((a : ℚ) + n) * d + n * a ≤ d' := by exact_mod_cast h3
    have h5 : (n : ℚ) = ((m : ℚ) + 1) * a := by exact_mod_cast e2
    have h6 : (0 : ℚ) ≤ (a : ℚ) + n := by positivity
    have h7 : ((a : ℚ) + n) * ((2 + h) * n) ≤ ((a : ℚ) + n) * d := mul_le_mul_of_nonneg_left ih h6
    have h8 : (0 : ℚ) < (m : ℚ) + 1 + 1 := by positivity
    have h9 : (a : ℚ) + n = ((m : ℚ) + 1 + 1) * a := by rw [h5]; ring
    have h10 : 1 / ((m : ℚ) + 1 + 1) * ((a : ℚ) + n) = a := by
      rw [h9, ← mul_assoc, one_div, inv_mul_cancel₀ h8.ne', one_mul]
    have h11 : (2 + (h + 1 / (((m + 1 : ℕ) : ℚ) + 1))) * (((a + n) * n : ℕ) : ℚ)
        = ((a : ℚ) + n) * ((2 + h) * n) + n * (1 / ((m : ℚ) + 1 + 1) * ((a : ℚ) + n)) := by
      push_cast; ring
    rw [h11, h10]
    linarith

/-- **Theorem 1.1**, for the region of the plan `P_m`, with the number of its rectangles as `k`. -/
theorem growth : Growth := by
  intro m
  have hP : (plans m).Good := plans_good m
  obtain ⟨e1, _, e3⟩ := plans_numbers m
  refine ⟨(plans m).region, Fintype.card (plans m).I, Plan.region_nonempty hP, Plan.region_connected hP,
    Plan.region_noCornerContact hP, Plan.region_unionOf hP, e3, ?_⟩
  have h1 : ((plans m).D.card : ℚ) ≤ (pBar (plans m).region : ℚ) := by exact_mod_cast Plan.card_D_le_pBar hP
  have h2 := plans_runs m
  have h3 : (Fintype.card (plans m).I : ℚ) = 2 * (Fintype.card (plans m).N : ℚ) := by exact_mod_cast e1
  have h4 : (1 + H (m + 1) / 2) * (Fintype.card (plans m).I : ℚ)
      = (2 + H (m + 1)) * (Fintype.card (plans m).N : ℚ) := by rw [h3]; ring
  rw [h4]
  exact h2.trans h1

/-! ## The harmonic numbers are unbounded -/

/-- The next `j ≤ n` terms after `H n` add at least `j / (2 n)`. -/
theorem H_add (n j : ℕ) (hj : j ≤ n) (hn : 0 < n) : H n + (j : ℚ) * (1 / (2 * (n : ℚ))) ≤ H (n + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : H (n + (j + 1)) = H (n + j) + 1 / (((n + j : ℕ) : ℚ) + 1) := H_succ (n + j)
    have h3 : ((n + j : ℕ) : ℚ) + 1 ≤ 2 * (n : ℚ) := by
      have h4 : n + j + 1 ≤ 2 * n := by omega
      exact_mod_cast h4
    have h5 : (0 : ℚ) < ((n + j : ℕ) : ℚ) + 1 := by positivity
    have h6 : 1 / (2 * (n : ℚ)) ≤ 1 / (((n + j : ℕ) : ℚ) + 1) := one_div_le_one_div_of_le h5 h3
    have h7 : ((j + 1 : ℕ) : ℚ) * (1 / (2 * (n : ℚ))) = (j : ℚ) * (1 / (2 * (n : ℚ))) + 1 / (2 * (n : ℚ)) := by
      push_cast; ring
    rw [h2, h7]
    linarith

/-- `H (2^n) ≥ 1 + n / 2` -/
theorem H_two_pow (n : ℕ) : 1 + (n : ℚ) / 2 ≤ H (2 ^ n) := by
  induction n with
  | zero =>
    have h1 : H (2 ^ 0) = 1 := by
      have h2 : H (0 + 1) = H 0 + 1 / (((0 : ℕ) : ℚ) + 1) := H_succ 0
      have h3 : H 0 = 0 := Finset.sum_range_zero _
      rw [h3] at h2
      have h4 : (2 : ℕ) ^ 0 = 0 + 1 := rfl
      rw [h4, h2]; norm_num
    rw [h1]; norm_num
  | succ n ih =>
    have h0 : 0 < 2 ^ n := Nat.two_pow_pos n
    have h1 := H_add (2 ^ n) (2 ^ n) le_rfl h0
    have h2 : (2 : ℕ) ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, mul_two]
    rw [h2] at h1
    have h3 : (0 : ℚ) < ((2 ^ n : ℕ) : ℚ) := by exact_mod_cast h0
    have h4 : ((2 ^ n : ℕ) : ℚ) * (1 / (2 * ((2 ^ n : ℕ) : ℚ))) = 1 / 2 := by field_simp
    rw [h4] at h1
    push_cast
    linarith

/-- **No constant factor is possible.** This is Theorem 1.1 for `m = 2^(4 c) - 1`. -/
theorem unbounded : Unbounded := by
  intro c
  obtain ⟨R, k, h1, h2, h3, h4, _, h6⟩ := growth (2 ^ (4 * c) - 1)
  refine ⟨R, h1, h2, h3, ?_⟩
  have h7 : 2 ^ (4 * c) - 1 + 1 = 2 ^ (4 * c) := Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)
  rw [h7] at h6
  have h8 := H_two_pow (4 * c)
  have h9 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      obtain ⟨Q, _, hQ⟩ := h4
      obtain ⟨p, hp⟩ := h1
      obtain ⟨i, _⟩ := (hQ p).1 hp
      exact i.elim0
    · exact h
  have h10 : (0 : ℚ) < (k : ℚ) := by exact_mod_cast h9
  have h11 : (c : ℚ) < 1 + H (2 ^ (4 * c)) / 2 := by
    push_cast at h8
    linarith
  have h12 : (c : ℚ) * k < (1 + H (2 ^ (4 * c)) / 2) * k := mul_lt_mul_of_pos_right h11 h10
  have h13 : ((c * k : ℕ) : ℚ) < (pBar R : ℚ) := by
    push_cast
    exact h12.trans_le h6
  have h14 : c * k < pBar R := by exact_mod_cast h13
  exact (Nat.mul_le_mul_left c (theta_le h4)).trans_lt h14

end RectangleCovers
