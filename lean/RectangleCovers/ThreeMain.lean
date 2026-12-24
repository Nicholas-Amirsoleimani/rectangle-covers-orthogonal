module

public import RectangleCovers.ThreeGood
public import RectangleCovers.ThreeLower
public import RectangleCovers.ThreeUpper
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Theorem 1.3: `θ = n(3m+4)` and `α = n(2m+4) + m` for the regions `S_{m,n}` -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- `θ(S_{m,n}) = n(3m+4)` -/
theorem theta_S {m n : ℕ} (hm : 1 ≤ m) : theta (Three.S m n) = n * (3 * m + 4) :=
  le_antisymm (Three.theta_upper hm) (Three.theta_lower hm)

/-- `α(S_{m,n}) = n(2m+4) + m` -/
theorem alpha_S {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : alpha (Three.S m n) = n * (2 * m + 4) + m :=
  le_antisymm (Three.alpha_upper hm hn) (Three.alpha_lower hm hn)

/-- **Theorem 1.3.** The region is `S_{m,n}`, as in the paper. -/
theorem threeHalves : ThreeHalves := fun m n hm hn =>
  ⟨Three.S m n, Three.S_nonempty hm hn, Three.S_connected hm, Three.S_noCornerContact hm, theta_S hm, alpha_S hm hn⟩

/-- For every `ε > 0` there is a region with `θ/α > 3/2 - ε`: take `n = m` with `m > 2/ε`, so that `θ/α = (3m+4)/(2m+5)`. -/
theorem nearThreeHalves : NearThreeHalves := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have h0 : (0 : ℚ) < 2 / ε := by positivity
  have h1 : (0 : ℚ) < (m : ℚ) := h0.trans hm
  have h2 : 1 ≤ m := Nat.cast_pos.1 h1
  have h3 : 2 < (m : ℚ) * ε := (div_lt_iff₀ hε).1 hm
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := threeHalves m m h2 h2
  refine ⟨R, r1, r2, r3, ?_, ?_⟩
  · rw [r5]
    omega
  · have e4 : (theta R : ℚ) = (m : ℚ) * (3 * (m : ℚ) + 4) := by rw [r4]; push_cast; ring
    have e5 : (alpha R : ℚ) = (m : ℚ) * (2 * (m : ℚ) + 5) := by rw [r5]; push_cast; ring
    have h6 : (0 : ℚ) < (m : ℚ) * (2 * (m : ℚ) + 5) := by positivity
    rw [e4, e5, lt_div_iff₀ h6]
    have h7 : 0 < (m : ℚ) * ((m : ℚ) * ε - 2) := mul_pos h1 (by linarith)
    have h8 : 0 < (m : ℚ) * ε := by positivity
    nlinarith [h7, h8, h1]

end RectangleCovers
