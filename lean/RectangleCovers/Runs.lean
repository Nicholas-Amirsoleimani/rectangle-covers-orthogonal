module

public import RectangleCovers.Plan
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Linarith

/-! # Runs of one admissible plan

What the later files need about runs before the step comes in. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.Plan
variable {P : Plan} {σ a b : ℤ}

/-- In an admissible plan all sides and events lie in `[0, M)`. -/
theorem Good.l_mem (hP : P.Good) (i : P.I) : 0 ≤ P.l i ∧ P.l i < P.M :=
  ⟨hP.l0 i, (hP.lr i).trans (hP.rM i)⟩

theorem Good.r_mem (hP : P.Good) (i : P.I) : 0 ≤ P.r i ∧ P.r i < P.M :=
  ⟨((hP.l0 i).trans_lt (hP.lr i)).le, hP.rM i⟩

theorem Good.s_mem (hP : P.Good) (i : P.I) : 0 ≤ P.s i ∧ P.s i < P.M :=
  ⟨hP.s0 i, (hP.se i).trans (hP.eM i)⟩

theorem Good.e_mem (hP : P.Good) (i : P.I) : 0 ≤ P.e i ∧ P.e i < P.M :=
  ⟨((hP.s0 i).trans_lt (hP.se i)).le, hP.eM i⟩

theorem Good.p_mem (hP : P.Good) (o : P.O) : 0 ≤ P.p o ∧ P.p o < P.M := hP.l_mem (P.opn o)
theorem Good.q_mem (hP : P.Good) (o : P.O) : 0 ≤ P.q o ∧ P.q o < P.M := hP.r_mem (P.opn o)
theorem Good.rho_mem (hP : P.Good) (t : P.N) : 0 ≤ P.rho t ∧ P.rho t < P.M := hP.r_mem (P.node t)
theorem Good.tau_mem (hP : P.Good) (t : P.N) : 0 ≤ P.tau t ∧ P.tau t < P.M := hP.s_mem (P.node t)
theorem Good.pq (hP : P.Good) (o : P.O) : P.p o < P.q o := hP.lr (P.opn o)

/-- The state and the two ends of a run lie in `[0, M)`. -/
theorem Run.bounds (hP : P.Good) (h : P.Run σ a b) : (0 ≤ σ ∧ σ < P.M) ∧ (0 ≤ a ∧ a < P.M) ∧ 0 ≤ b ∧ b < P.M := by
  obtain ⟨i, hi, e1⟩ := h.left
  obtain ⟨j, _, e2⟩ := h.right
  have h1 := hP.l_mem i
  have h2 := hP.r_mem j
  have h3 := hP.s_mem i
  have h4 := hP.e_mem i
  have h5 : P.s i ≤ σ ∧ σ < P.e i := hi
  omega

/-- The left end of a run is not a right side. -/
theorem Run.ne_right (hP : P.Good) (h : P.Run σ a b) (i : P.I) : a ≠ P.r i := by
  obtain ⟨j, _, e⟩ := h.left
  rw [← e]
  exact hP.sides j i

/-- The right end of a run is not a left side. -/
theorem Run.ne_left (hP : P.Good) (h : P.Run σ a b) (i : P.I) : b ≠ P.l i := by
  obtain ⟨j, _, e⟩ := h.right
  rw [← e]
  exact (hP.sides i j).symm

/-- Every column of a run is covered by an active rectangle. -/
theorem Run.cover (hP : P.Good) (h : P.Run σ a b) {x : ℤ} (h1 : a ≤ x) (h2 : x < b) :
    ∃ i, P.Act σ i ∧ P.l i ≤ x ∧ x < P.r i := by
  classical
  obtain ⟨i₀, hi₀, e₀⟩ := h.left
  have m : ∀ i, i ∈ (Finset.univ.filter fun i => P.Act σ i ∧ a ≤ P.l i ∧ P.l i ≤ x) ↔
      P.Act σ i ∧ a ≤ P.l i ∧ P.l i ≤ x := fun i => by
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i => P.Act σ i ∧ a ≤ P.l i ∧ P.l i ≤ x) P.r ⟨i₀, (m i₀).2 ⟨hi₀, by omega, by omega⟩⟩
  obtain ⟨hi1, hi2, hi3⟩ := (m i).1 hi
  rcases lt_or_ge x (P.r i) with h3 | h3
  · exact ⟨i, hi1, hi3, h3⟩
  · exfalso
    obtain ⟨j, hj, j1, j2⟩ := h.join i hi1 hi2 (by omega)
    have h4 := h.apart j hj
    have h5 := hP.lr i
    have h6 : P.r j ≤ P.r i := by
      rcases h4 with h4 | h4 | h4
      · omega
      · omega
      · exact hmax j ((m j).2 ⟨hj, by omega, by omega⟩)
    omega

/-- From state `E` on, only open rectangles are active. -/
theorem act_E (hP : P.Good) {i : P.I} {τ : ℤ} (h1 : P.E ≤ τ) (h : P.Act τ i) : ∃ o, P.opn o = i := by
  by_contra h2
  have h3 := hP.h2e i fun o ho => h2 ⟨o, ho⟩
  have h4 : P.s i ≤ τ ∧ τ < P.e i := h
  omega

/-- In state `E` every open rectangle is a run. -/
theorem open_run (hP : P.Good) (o : P.O) : P.Run P.E (P.p o) (P.q o) := by
  have h0 : P.Act P.E (P.opn o) := ⟨hP.h2s _, hP.h2o o⟩
  refine ⟨hP.pq o, ⟨P.opn o, h0, rfl⟩, ⟨P.opn o, h0, rfl⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨o', rfl⟩ := act_E hP le_rfl hi
    rw [r_opn, l_opn]
    rcases eq_or_ne o' o with e | e
    · subst e; omega
    · have h1 := hP.h1 o' o e
      omega
  · intro i hi h1 h2
    exfalso
    obtain ⟨o', rfl⟩ := act_E hP le_rfl hi
    rw [l_opn] at h1
    rw [r_opn] at h2
    have h3 := hP.pq o'
    rcases eq_or_ne o' o with e | e
    · subst e; omega
    · have h4 := hP.h1 o' o e
      omega

/-- The statement (4.1): every run occurs in some state up to `E`. -/
theorem Run.early (hP : P.Good) (h : P.Run σ a b) : ∃ σ', σ' ≤ P.E ∧ P.Run σ' a b := by
  rcases le_or_gt σ P.E with h1 | h1
  · exact ⟨σ, h1, h⟩
  · obtain ⟨i, hi, e1⟩ := h.left
    obtain ⟨o, rfl⟩ := act_E hP h1.le hi
    rw [l_opn] at e1
    have h2 := hP.pq o
    have h3 := h.apart _ hi
    rw [r_opn, l_opn] at h3
    have hab := h.lt
    have h4 : P.q o = b := by
      rcases lt_trichotomy (P.q o) b with h5 | h5 | h5
      · exfalso
        obtain ⟨j, hj, j1, j2⟩ := h.join _ hi (by rw [l_opn]; omega) (by rw [r_opn]; omega)
        obtain ⟨o', rfl⟩ := act_E hP h1.le hj
        rw [l_opn, r_opn] at j1
        rw [r_opn, r_opn] at j2
        have h6 : o' ≠ o := fun e => by subst e; omega
        have h7 := hP.h1 o' o h6
        omega
      · exact h5
      · omega
    have h5 := open_run hP o
    rw [e1, h4] at h5
    exact ⟨P.E, le_rfl, h5⟩

/-- In an admissible plan, `D(P)` consists of all pairs that are a run in some state. -/
theorem mem_D (hP : P.Good) {z : ℤ × ℤ} : z ∈ P.D ↔ ∃ σ, P.Run σ z.1 z.2 := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.1 h).2
  · intro h
    obtain ⟨σ, hσ⟩ := h
    obtain ⟨_, h1, h2⟩ := hσ.bounds hP
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Ico.2 h1, Finset.mem_Ico.2 h2⟩, σ, hσ⟩

end RectangleCovers.Plan
