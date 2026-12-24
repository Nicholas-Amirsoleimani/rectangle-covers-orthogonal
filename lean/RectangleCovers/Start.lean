module

public import RectangleCovers.Runs

/-! # The first plan (Section 3.3) -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- in state 0, the run `(0, 2)` -/
theorem start_run_02 : start.Run 0 0 2 := by
  refine ⟨by decide, ⟨false, ?_, rfl⟩, ⟨false, ?_, rfl⟩, ?_, ?_⟩
  · show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < 2
    decide
  · show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < 2
    decide
  · intro (i : Bool) hi
    cases i with
    | false => exact Or.inr (Or.inr (show (0 : ℤ) ≤ 0 ∧ (2 : ℤ) ≤ 2 by decide))
    | true =>
      have h : (1 : ℤ) ≤ 0 ∧ (0 : ℤ) < 3 := hi
      omega
  · intro (i : Bool) hi _ h2
    cases i with
    | false =>
      have h : (2 : ℤ) < 2 := h2
      omega
    | true =>
      have h : (1 : ℤ) ≤ 0 ∧ (0 : ℤ) < 3 := hi
      omega

/-- in state 1, the run `(0, 3)` -/
theorem start_run_03 : start.Run 1 0 3 := by
  refine ⟨by decide, ⟨false, ?_, rfl⟩, ⟨true, ?_, rfl⟩, ?_, ?_⟩
  · show (0 : ℤ) ≤ 1 ∧ (1 : ℤ) < 2
    decide
  · show (1 : ℤ) ≤ 1 ∧ (1 : ℤ) < 3
    decide
  · intro (i : Bool) _
    cases i with
    | false => exact Or.inr (Or.inr (show (0 : ℤ) ≤ 0 ∧ (2 : ℤ) ≤ 3 by decide))
    | true => exact Or.inr (Or.inr (show (0 : ℤ) ≤ 1 ∧ (3 : ℤ) ≤ 3 by decide))
  · intro (i : Bool) _ _ h2
    cases i with
    | false =>
      exact ⟨true, show (1 : ℤ) ≤ 1 ∧ (1 : ℤ) < 3 by decide, show (1 : ℤ) < 2 by decide,
        show (2 : ℤ) < 3 by decide⟩
    | true =>
      have h : (3 : ℤ) < 3 := h2
      omega

/-- in state 2, the run `(1, 3)` -/
theorem start_run_13 : start.Run 2 1 3 := by
  refine ⟨by decide, ⟨true, ?_, rfl⟩, ⟨true, ?_, rfl⟩, ?_, ?_⟩
  · show (1 : ℤ) ≤ 2 ∧ (2 : ℤ) < 3
    decide
  · show (1 : ℤ) ≤ 2 ∧ (2 : ℤ) < 3
    decide
  · intro (i : Bool) hi
    cases i with
    | false =>
      have h : (0 : ℤ) ≤ 2 ∧ (2 : ℤ) < 2 := hi
      omega
    | true => exact Or.inr (Or.inr (show (1 : ℤ) ≤ 1 ∧ (3 : ℤ) ≤ 3 by decide))
  · intro (i : Bool) hi _ h2
    cases i with
    | false =>
      have h : (0 : ℤ) ≤ 2 ∧ (2 : ℤ) < 2 := hi
      omega
    | true =>
      have h : (3 : ℤ) < 3 := h2
      omega

theorem start_meet : start.Meet false true := by
  show (0 : ℤ) < 3 ∧ (1 : ℤ) < 2 ∧ (0 : ℤ) < 3 ∧ (1 : ℤ) < 2
  decide

/-- `P₀` is admissible. -/
theorem start_good : start.Good where
  lr := by intro (i : Bool); cases i <;> decide
  se := by intro (i : Bool); cases i <;> decide
  l0 := by intro (i : Bool); cases i <;> decide
  rM := by intro (i : Bool); cases i <;> decide
  s0 := by intro (i : Bool); cases i <;> decide
  eM := by intro (i : Bool); cases i <;> decide
  sides := by intro (i : Bool) (j : Bool); cases i <;> cases j <;> decide
  events := by intro (i : Bool) (j : Bool); cases i <;> cases j <;> decide
  rho_inj := fun _ _ _ => rfl
  tau_inj := fun _ _ _ => rfl
  h1 := fun _ _ h => (h rfl).elim
  h2s := by intro (i : Bool); cases i <;> decide
  h2e := by
    intro (i : Bool) h
    cases i with
    | false => exact show (2 : ℤ) ≤ 2 by decide
    | true => exact (h () rfl).elim
  h2o := fun _ => show (2 : ℤ) < 3 by decide
  h3 := fun _ => ⟨0, start_run_02⟩
  h5 := by
    intro (i : Bool) (j : Bool)
    have h1 : start.Meet true false := ⟨start_meet.2.1, start_meet.1, start_meet.2.2.2, start_meet.2.2.1⟩
    cases i with
    | false =>
      cases j with
      | false => exact Relation.ReflTransGen.refl
      | true => exact Relation.ReflTransGen.single start_meet
    | true =>
      cases j with
      | false => exact Relation.ReflTransGen.single h1
      | true => exact Relation.ReflTransGen.refl
  neN := ⟨()⟩
  neO := ⟨()⟩

/-- `|D(P₀)| ≥ 3`, because of the runs `(0, 2)`, `(0, 3)` and `(1, 3)`. -/
theorem start_card_D : 3 ≤ start.D.card := by
  have h : ({(0, 2), (0, 3), (1, 3)} : Finset (ℤ × ℤ)) ⊆ start.D := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz
    · rw [hz]; exact (Plan.mem_D start_good).2 ⟨0, start_run_02⟩
    · rw [hz]; exact (Plan.mem_D start_good).2 ⟨1, start_run_03⟩
    · rw [hz]; exact (Plan.mem_D start_good).2 ⟨2, start_run_13⟩
  have h2 : ({(0, 2), (0, 3), (1, 3)} : Finset (ℤ × ℤ)).card = 3 := by decide
  rw [← h2]
  exact Finset.card_le_card h

/-- `k₀ = 2` -/
theorem start_card_I : Fintype.card start.I = 2 := Fintype.card_bool
/-- `N₀ = 1` -/
theorem start_card_N : Fintype.card start.N = 1 := Fintype.card_unit
/-- `A₀ = 1` -/
theorem start_card_O : Fintype.card start.O = 1 := Fintype.card_unit

end RectangleCovers
