module

public import RectangleCovers.Main
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Growth (Section 6.7)

The paper shows with the second Borel–Cantelli lemma that `|E| / k` is unbounded. Here is a shorter way. Let
`x_n = A_n / k_n`.

In the step from the plan `n` to the next one, `|E| / k` grows by at least `x_(n+1) / 2` (`E_ge`), and the hubs
receive on average at most `x_(n+1)` leaves (`Y_le`). Suppose that from some plan `M` on, `|E| / k` grew by less
than `1/4` altogether. Then from `M` on, a hub has received less than `1/2` leaf on average. Let `L` be so large
that no hub of the plan `M` has more than `L + 1` leaves. Then in all later plans, the leaves beyond the first
`L + 1` ones of their hub are at most half as many as the hubs. As there are twice as many leaves as hubs, at
least `k / (4 L)` hubs have two or more leaves (`few`). Therefore `1 / x` grows by at most `2 L` in every step
(`inv_x_le`), so the numbers `x_n` are at least as large as the terms of a harmonic series. But then their sum is
unbounded, a contradiction. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- What the proof needs to know about the numbers of the plans `0, 1, 2, ...`. The plan `n` has `k n` rectangles,
`A n` early and `A n` late ones, `N n` nodes, `U n` hubs, `2 * U n` leaves, and `E n` pairs in `Es`. The number
`Y L n` counts the leaves beyond the first `L + 1` leaves of their hub. -/
structure Numbers (k A N U E : ℕ → ℕ) (Y : ℕ → ℕ → ℕ) : Prop where
  /-- the number of copies is `A^2 + 2 A N` -/
  k_succ : ∀ n, k (n + 1) = (A n * A n + 2 * (N n * A n)) * k n
  /-- in every inserted copy there are `A` early and `A` late rectangles -/
  A_succ : ∀ n, A (n + 1) = 2 * (N n * A n) * A n
  /-- all copies of hubs are hubs -/
  U_succ : ∀ n, U (n + 1) = (A n * A n + 2 * (N n * A n)) * U n
  /-- the count in Proposition 6.6 -/
  E_succ : ∀ n, (A n * A n + 2 * (N n * A n)) * E n + A n * A n * N n ≤ E (n + 1)
  /-- the hubs receive `A^2 N` leaves -/
  Y_succ : ∀ L n, Y L (n + 1) ≤ (A n * A n + 2 * (N n * A n)) * Y L n + A n * A n * N n
  /-- many hubs have at least two leaves; there is one node for each of them -/
  few : ∀ L n, U n ≤ N n * L + Y L n
  /-- no hub has more leaves than there are leaves -/
  Y_zero : ∀ n, ∃ L, Y L n = 0
  /-- there are `k / 2` hubs -/
  k_eq : ∀ n, k n = 2 * U n
  A_pos : ∀ n, 0 < A n
  U_pos : ∀ n, 0 < U n

/-! ## One step, with fractions -/

/-- `|E| / k` grows by at least `x' / 2`, where `x' = A' / k'` belongs to the new plan. -/
theorem step_E {a n k e e' : ℚ} (ha : 0 < a) (hn : 0 < n) (hk : 0 < k)
    (h : (a * a + 2 * (n * a)) * e + a * a * n ≤ e') :
    e / k + 2 * (n * a) * a / ((a * a + 2 * (n * a)) * k) / 2 ≤ e' / ((a * a + 2 * (n * a)) * k) := by
  have h1 : 0 < a * a + 2 * (n * a) := by positivity
  have h2 : 0 < (a * a + 2 * (n * a)) * k := mul_pos h1 hk
  have h3 : e / k + 2 * (n * a) * a / ((a * a + 2 * (n * a)) * k) / 2
      = ((a * a + 2 * (n * a)) * e + a * a * n) / ((a * a + 2 * (n * a)) * k) := by
    rw [div_div, div_add_div _ _ hk.ne' (mul_pos h2 two_pos).ne', div_eq_div_iff (mul_pos hk (mul_pos h2 two_pos)).ne' h2.ne']
    ring
  rw [h3]
  exact div_le_div_of_nonneg_right h h2.le

/-- The average of `Y` over all hubs grows by at most `x'`. -/
theorem step_Y {a n u y y' : ℚ} (ha : 0 < a) (hn : 0 < n) (hu : 0 < u)
    (h : y' ≤ (a * a + 2 * (n * a)) * y + a * a * n) :
    y' / ((a * a + 2 * (n * a)) * u) ≤ y / u + 2 * (n * a) * a / ((a * a + 2 * (n * a)) * (2 * u)) := by
  have h1 : 0 < a * a + 2 * (n * a) := by positivity
  have h2 : 0 < (a * a + 2 * (n * a)) * u := mul_pos h1 hu
  have h4 : 0 < (a * a + 2 * (n * a)) * (2 * u) := mul_pos h1 (mul_pos two_pos hu)
  have h3 : y / u + 2 * (n * a) * a / ((a * a + 2 * (n * a)) * (2 * u))
      = ((a * a + 2 * (n * a)) * y + a * a * n) / ((a * a + 2 * (n * a)) * u) := by
    rw [div_add_div _ _ hu.ne' h4.ne', div_eq_div_iff (mul_pos hu h4).ne' h2.ne']
    ring
  rw [h3]
  exact div_le_div_of_nonneg_right h h2.le

/-- `1 / x' = 1 / x + k / (2 N)` -/
theorem step_x {a n k : ℚ} (ha : 0 < a) (hn : 0 < n) (hk : 0 < k) :
    (a * a + 2 * (n * a)) * k / (2 * (n * a) * a) = k / a + k / (2 * n) := by
  have h1 : 0 < 2 * (n * a) * a := by positivity
  rw [div_add_div _ _ ha.ne' (mul_pos two_pos hn).ne', div_eq_div_iff h1.ne' (mul_pos ha (mul_pos two_pos hn)).ne']
  ring

/-! ## The sum -/

namespace Numbers
variable {k A N U E : ℕ → ℕ} {Y : ℕ → ℕ → ℕ}

theorem k_pos (h : Numbers k A N U E Y) (n : ℕ) : 0 < k n := by
  have h1 := h.k_eq n
  have h2 := h.U_pos n
  omega

/-- In every plan there is a hub with at least two leaves. -/
theorem N_pos (h : Numbers k A N U E Y) (n : ℕ) : 0 < N n := by
  obtain ⟨L, hL⟩ := h.Y_zero n
  have h1 := h.few L n
  have h2 := h.U_pos n
  rcases Nat.eq_zero_or_pos (N n) with h3 | h3
  · rw [h3, hL, zero_mul] at h1
    omega
  · exact h3

/-- `x_n = A_n / k_n` -/
def x (A k : ℕ → ℕ) (n : ℕ) : ℚ := (A n : ℚ) / (k n : ℚ)

theorem x_succ (h : Numbers k A N U E Y) (n : ℕ) :
    x A k (n + 1) = 2 * ((N n : ℚ) * A n) * A n / (((A n : ℚ) * A n + 2 * ((N n : ℚ) * A n)) * k n) := by
  show (A (n + 1) : ℚ) / (k (n + 1) : ℚ) = _
  rw [h.A_succ n, h.k_succ n]
  push_cast
  ring

theorem x_pos (h : Numbers k A N U E Y) (n : ℕ) : 0 < x A k n := by
  have h1 : (0 : ℚ) < (A n : ℚ) := by exact_mod_cast h.A_pos n
  have h2 : (0 : ℚ) < (k n : ℚ) := by exact_mod_cast h.k_pos n
  exact div_pos h1 h2

/-- `step_E` for the plan `n` -/
theorem E_ge (h : Numbers k A N U E Y) (n : ℕ) :
    (E n : ℚ) / k n + x A k (n + 1) / 2 ≤ (E (n + 1) : ℚ) / k (n + 1) := by
  have h1 : (0 : ℚ) < (A n : ℚ) := by exact_mod_cast h.A_pos n
  have h2 : (0 : ℚ) < (k n : ℚ) := by exact_mod_cast h.k_pos n
  have h3 : (0 : ℚ) < (N n : ℚ) := by exact_mod_cast h.N_pos n
  have h4 : ((A n : ℚ) * A n + 2 * ((N n : ℚ) * A n)) * E n + (A n : ℚ) * A n * N n ≤ (E (n + 1) : ℚ) := by
    exact_mod_cast h.E_succ n
  have h5 : (k (n + 1) : ℚ) = ((A n : ℚ) * A n + 2 * ((N n : ℚ) * A n)) * k n := by exact_mod_cast h.k_succ n
  rw [h.x_succ n, h5]
  exact step_E h1 h3 h2 h4

/-- `step_Y` for the plan `n` -/
theorem Y_le (h : Numbers k A N U E Y) (L n : ℕ) :
    (Y L (n + 1) : ℚ) / U (n + 1) ≤ (Y L n : ℚ) / U n + x A k (n + 1) := by
  have h1 : (0 : ℚ) < (A n : ℚ) := by exact_mod_cast h.A_pos n
  have h2 : (0 : ℚ) < (U n : ℚ) := by exact_mod_cast h.U_pos n
  have h3 : (0 : ℚ) < (N n : ℚ) := by exact_mod_cast h.N_pos n
  have h4 : (Y L (n + 1) : ℚ) ≤ ((A n : ℚ) * A n + 2 * ((N n : ℚ) * A n)) * Y L n + (A n : ℚ) * A n * N n := by
    exact_mod_cast h.Y_succ L n
  have h5 : (U (n + 1) : ℚ) = ((A n : ℚ) * A n + 2 * ((N n : ℚ) * A n)) * U n := by exact_mod_cast h.U_succ n
  have h6 : (k n : ℚ) = 2 * (U n : ℚ) := by exact_mod_cast h.k_eq n
  rw [h.x_succ n, h5, h6]
  exact step_Y h1 h3 h2 h4

/-- If the leaves beyond the first `L + 1` ones of their hub are at most half as many as the hubs, then `1 / x`
grows by at most `2 L` in the next step. -/
theorem inv_x_le (h : Numbers k A N U E Y) (L n : ℕ) (hY : (Y L n : ℚ) / U n ≤ 1 / 2) :
    1 / x A k (n + 1) ≤ 1 / x A k n + 2 * (L : ℚ) := by
  have h1 : (0 : ℚ) < (A n : ℚ) := by exact_mod_cast h.A_pos n
  have h2 : (0 : ℚ) < (k n : ℚ) := by exact_mod_cast h.k_pos n
  have h3 : (0 : ℚ) < (N n : ℚ) := by exact_mod_cast h.N_pos n
  have h4 : (0 : ℚ) < (U n : ℚ) := by exact_mod_cast h.U_pos n
  have h5 : (U n : ℚ) ≤ (N n : ℚ) * L + Y L n := by exact_mod_cast h.few L n
  have h6 : (k n : ℚ) = 2 * (U n : ℚ) := by exact_mod_cast h.k_eq n
  have h7 : (Y L n : ℚ) ≤ 1 / 2 * U n := (div_le_iff₀ h4).1 hY
  have h8 : (k n : ℚ) / (2 * N n) ≤ 2 * (L : ℚ) := by
    rw [div_le_iff₀ (mul_pos two_pos h3), h6]
    linarith
  have h9 : 1 / x A k n = (k n : ℚ) / A n := one_div_div _ _
  rw [h.x_succ n, one_div_div, step_x h1 h3 h2, h9]
  linarith

/-- From every plan `M` on, `|E| / k` grows by at least `1/4` until some later plan. -/
theorem gain (h : Numbers k A N U E Y) (M : ℕ) : ∃ n, (E M : ℚ) / k M + 1 / 4 ≤ (E n : ℚ) / k n := by
  by_contra hno
  have hlt : ∀ n, (E n : ℚ) / k n < (E M : ℚ) / k M + 1 / 4 := fun n => not_le.1 fun h1 => hno ⟨n, h1⟩
  obtain ⟨L, hL⟩ := h.Y_zero M
  have hs : ∀ i, (E M : ℚ) / k M + (∑ j ∈ Finset.range i, x A k (M + j + 1)) / 2 ≤ (E (M + i) : ℚ) / k (M + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := h.E_ge (M + i)
      have h2 : M + (i + 1) = M + i + 1 := rfl
      rw [Finset.sum_range_succ, h2]
      linarith
  have hy : ∀ i, (Y L (M + i) : ℚ) / U (M + i) ≤ ∑ j ∈ Finset.range i, x A k (M + j + 1) := by
    intro i
    induction i with
    | zero => simp [hL]
    | succ i ih =>
      have h1 := h.Y_le L (M + i)
      have h2 : M + (i + 1) = M + i + 1 := rfl
      rw [Finset.sum_range_succ, h2]
      linarith
  have hhalf : ∀ i, ∑ j ∈ Finset.range i, x A k (M + j + 1) < 1 / 2 := by
    intro i
    have h1 := hs i
    have h2 := hlt (M + i)
    linarith
  obtain ⟨c₁, hc₁⟩ := exists_nat_ge (1 / x A k M)
  have hx0 : 0 < 1 / x A k M := one_div_pos.2 (h.x_pos M)
  have hL0 : (0 : ℚ) ≤ (L : ℚ) := Nat.cast_nonneg L
  have hc0 : (0 : ℚ) < (c₁ : ℚ) + 2 * L := by linarith
  have hinv : ∀ i : ℕ, 1 / x A k (M + i) ≤ ((c₁ : ℚ) + 2 * L) * ((i : ℚ) + 1) := by
    intro i
    induction i with
    | zero =>
      have h1 : ((c₁ : ℚ) + 2 * L) * (((0 : ℕ) : ℚ) + 1) = (c₁ : ℚ) + 2 * L := by push_cast; ring
      rw [h1]
      show 1 / x A k M ≤ _
      linarith
    | succ i ih =>
      have h1 := h.inv_x_le L (M + i) ((hy i).trans (hhalf i).le)
      have h2 : M + (i + 1) = M + i + 1 := rfl
      have h3 : ((c₁ : ℚ) + 2 * L) * (((i + 1 : ℕ) : ℚ) + 1) = ((c₁ : ℚ) + 2 * L) * ((i : ℚ) + 1) + c₁ + 2 * L := by
        push_cast; ring
      have h4 : (0 : ℚ) ≤ (c₁ : ℚ) := Nat.cast_nonneg c₁
      rw [h2, h3]
      linarith
  have hsum : ∀ i : ℕ, (H (i + 1) - 1) / ((c₁ : ℚ) + 2 * L) ≤ ∑ j ∈ Finset.range i, x A k (M + j + 1) := by
    intro i
    induction i with
    | zero =>
      have h1 : H (0 + 1) = 1 := by
        rw [H_succ]
        have h5 : H 0 = 0 := Finset.sum_range_zero _
        rw [h5]; norm_num
      rw [h1]; simp
    | succ i ih =>
      have h1 := hinv (i + 1)
      have h2 : M + (i + 1) = M + i + 1 := rfl
      rw [h2] at h1
      have h3 := h.x_pos (M + i + 1)
      have h4 : (0 : ℚ) < ((i + 1 : ℕ) : ℚ) + 1 := by positivity
      have h5 : 1 / (((c₁ : ℚ) + 2 * L) * (((i + 1 : ℕ) : ℚ) + 1)) ≤ x A k (M + i + 1) := by
        rw [div_le_iff₀ (mul_pos hc0 h4)]
        rw [div_le_iff₀ h3] at h1
        linarith
      have h6 : (H (i + 1 + 1) - 1) / ((c₁ : ℚ) + 2 * L)
          = (H (i + 1) - 1) / ((c₁ : ℚ) + 2 * L) + 1 / (((c₁ : ℚ) + 2 * L) * (((i + 1 : ℕ) : ℚ) + 1)) := by
        rw [H_succ (i + 1)]
        field_simp
        ring
      rw [Finset.sum_range_succ, h6]
      linarith
  have h1 := H_two_pow (c₁ + 2 * L)
  have h2 : 2 ^ (c₁ + 2 * L) - 1 + 1 = 2 ^ (c₁ + 2 * L) := Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)
  have h3 := hsum (2 ^ (c₁ + 2 * L) - 1)
  have h4 := hhalf (2 ^ (c₁ + 2 * L) - 1)
  rw [h2] at h3
  have h5 : (1 : ℚ) / 2 ≤ (H (2 ^ (c₁ + 2 * L)) - 1) / ((c₁ : ℚ) + 2 * L) := by
    rw [le_div_iff₀ hc0]
    push_cast at h1
    linarith
  linarith

/-- **Proposition 6.13: `|E| / k` is unbounded.** -/
theorem unbounded (h : Numbers k A N U E Y) (C : ℕ) : ∃ n, C * k n < E n := by
  have h1 : ∀ j : ℕ, ∃ n, (j : ℚ) * (1 / 4) ≤ (E n : ℚ) / k n := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, ?_⟩
      have h2 : (0 : ℚ) ≤ (E 0 : ℚ) / k 0 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h3 : (((0 : ℕ) : ℚ)) * (1 / 4) = 0 := by push_cast; ring
      rw [h3]; exact h2
    | succ j ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨n, hn⟩ := h.gain M
      refine ⟨n, ?_⟩
      have h3 : (((j + 1 : ℕ) : ℚ)) * (1 / 4) = (j : ℚ) * (1 / 4) + 1 / 4 := by push_cast; ring
      rw [h3]
      linarith
  obtain ⟨n, hn⟩ := h1 (4 * C + 1)
  refine ⟨n, ?_⟩
  have h2 : (0 : ℚ) < (k n : ℚ) := by exact_mod_cast h.k_pos n
  rw [le_div_iff₀ h2] at hn
  have h3 : ((C * k n : ℕ) : ℚ) < (E n : ℚ) := by
    push_cast at hn ⊢
    have h4 : ((4 * (C : ℚ) + 1) * (1 / 4)) * (k n : ℚ) = (C : ℚ) * k n + k n / 4 := by ring
    linarith
  exact_mod_cast h3

end Numbers

end RectangleCovers
