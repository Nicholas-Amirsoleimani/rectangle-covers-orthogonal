module

public import RectangleCovers.DelCount
public import RectangleCovers.DelStart
public import RectangleCovers.DelRegion
public import RectangleCovers.DelNum
public import RectangleCovers.DelStatement

/-! # Theorem 6.3

The plans are made one from the other by the step, beginning with the first plan of `RectangleCovers.DelStart`. By
`RectangleCovers.DelNum`, the number of the pairs in `Es` divided by the number of rectangles is unbounded. Then
the regions are joined with their copies in which rows and columns are exchanged. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- a two-sided plan with its hubs and leaves -/
structure TState where
  P : TPlan
  h : P.Hubs
  hP : P.Good
  g : TPlan.HubsGood h

/-- the plan `P'` with its hubs and leaves -/
def TState.next (s : TState) : TState where
  P := s.P.step s.g.nodes
  h := s.g.next
  hP := s.hP.step (s.g.nodesGood s.hP)
  g := s.g.next_good s.hP

/-- The plans of the second construction. (They are not exactly those of the paper, see
`RectangleCovers.DelPlan`.) -/
def tseq : ℕ → TState
  | 0 => ⟨tstart, hstart, tstart_good, hstart_good⟩
  | n + 1 => (tseq n).next

/-- the numbers of these plans -/
theorem tseq_numbers : Numbers (fun n => Fintype.card (tseq n).P.I) (fun n => Fintype.card (tseq n).P.O)
    (fun n => Fintype.card (tseq n).h.HN) (fun n => Fintype.card (tseq n).h.U) (fun n => (tseq n).P.Es.card)
    (fun L n => TPlan.HubsGood.excess (tseq n).h L) where
  k_succ := fun n => (tseq n).P.card_step_I (tseq n).g.nodes
  A_succ := fun n => (tseq n).P.card_step_O (tseq n).g.nodes
  U_succ := fun n => by
    show Fintype.card ((tseq n).P.Copy (tseq n).g.nodes × (tseq n).h.U) = _
    rw [Fintype.card_prod, TPlan.card_Copy]
    rfl
  E_succ := fun n => TPlan.card_Es_step (tseq n).hP ((tseq n).g.nodesGood (tseq n).hP)
  Y_succ := fun L n => (tseq n).g.excess_next L
  few := fun L n => (tseq n).g.hubs_few L
  Y_zero := fun n => ⟨_, TPlan.HubsGood.excess_zero (tseq n).h⟩
  k_eq := by
    intro n
    induction n with
    | zero =>
      show Fintype.card (Bool × Bool) = 2 * Fintype.card Bool
      rw [Fintype.card_prod, Fintype.card_bool]
    | succ n ih =>
      have h1 : Fintype.card (tseq (n + 1)).P.I = (tseq n).P.copies (tseq n).g.nodes * Fintype.card (tseq n).P.I :=
        (tseq n).P.card_step_I (tseq n).g.nodes
      have h2 : Fintype.card (tseq (n + 1)).h.U = (tseq n).P.copies (tseq n).g.nodes * Fintype.card (tseq n).h.U := by
        show Fintype.card ((tseq n).P.Copy (tseq n).g.nodes × (tseq n).h.U) = _
        rw [Fintype.card_prod, TPlan.card_Copy]
      have ih' : Fintype.card (tseq n).P.I = 2 * Fintype.card (tseq n).h.U := ih
      show Fintype.card (tseq (n + 1)).P.I = 2 * Fintype.card (tseq (n + 1)).h.U
      rw [h1, h2, ih']
      ring
  A_pos := fun n => Fintype.card_pos_iff.2 (tseq n).hP.neO
  U_pos := fun n => by
    obtain ⟨o⟩ := (tseq n).hP.neO
    exact Fintype.card_pos_iff.2 ⟨(tseq n).h.pm o⟩

/-- For a two-sided plan with the region `P` and `Q = double P M T`, the numbers `p*` of `Q` and of `Q` with rows
and columns exchanged are at least `|Es P|`. -/
theorem TPlan.Es_le_pStar {P : TPlan} (hP : P.Good) : P.Es.card ≤ pStar (double P.region P.M P.T) ∧
    P.Es.card ≤ pStar (transpose (double P.region P.M P.T)) := by
  classical
  have hB := TPlan.region_block hP
  constructor
  · refine card_le_pStar P.Es fun z hz => ?_
    obtain ⟨⟨x, τ, h⟩, _⟩ := TPlan.mem_Es.1 hz
    exact ⟨x, τ, Priv.in_double hB h⟩
  · have h1 : (P.Es.image fun z => (z.1 + (P.T + 1 + P.M), z.2 + (P.T + 1 + P.M))).card = P.Es.card := by
      refine Finset.card_image_of_injective _ fun z z' e => ?_
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have e1' : z.1 + (P.T + 1 + P.M) = z'.1 + (P.T + 1 + P.M) := e1
      have e2' : z.2 + (P.T + 1 + P.M) = z'.2 + (P.T + 1 + P.M) := e2
      exact Prod.ext (by omega) (by omega)
    rw [← h1]
    refine card_le_pStar _ fun z hz => ?_
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨⟨x, τ, h⟩, _⟩ := TPlan.mem_Es.1 hz'
    exact ⟨_, _, Priv.in_transpose hB h⟩

/-- A two-sided plan with `k` rectangles and more than `3 c k` pairs in `Es` gives a region as in Theorem 6.3 for
the number `c`, because `θ ≤ 2 k + 1 ≤ 3 k` for the region `Q`. -/
theorem TPlan.gives {P : TPlan} (hP : P.Good) {c : ℕ} (hn : 3 * c * Fintype.card P.I < P.Es.card) :
    ∃ R : Finset Cell, R.Nonempty ∧ Connected R ∧ NoCornerContact R ∧
      (∀ F, LeftOver R F ∨ LeftOver (transpose R) F → c * theta R < F.card) ∧
      c * theta R < min (pStar R) (pStar (transpose R)) := by
  have hB := TPlan.region_block hP
  obtain ⟨h1, h2⟩ := TPlan.Es_le_pStar hP
  have h3 : theta (double P.region P.M P.T) ≤ 2 * Fintype.card P.I + 1 :=
    theta_le (double_unionOf hP.M_pos (TPlan.region_unionOf hP))
  obtain ⟨o⟩ := hP.neO
  have h4 : 0 < Fintype.card P.I := Fintype.card_pos_iff.2 ⟨P.ear o⟩
  have h5 : c * theta (double P.region P.M P.T) < P.Es.card := by
    have h6 : c * theta (double P.region P.M P.T) ≤ c * (3 * Fintype.card P.I) := Nat.mul_le_mul_left c (by omega)
    have h7 : c * (3 * Fintype.card P.I) = 3 * c * Fintype.card P.I := by ring
    omega
  obtain ⟨p, hp⟩ := TPlan.region_nonempty hP
  refine ⟨double P.region P.M P.T, ⟨p, Finset.mem_union_left _ hp⟩, double_connected hB (TPlan.region_connected hP),
    double_noCornerContact hB (TPlan.region_noCornerContact hP), ?_, lt_min (h5.trans_le h1) (h5.trans_le h2)⟩
  rintro F (hF | hF)
  · exact h5.trans_le (h1.trans hF.pStar_le)
  · exact h5.trans_le (h2.trans hF.pStar_le)

/-- **Theorem 6.3.** -/
theorem deletion : Deletion := by
  intro c
  obtain ⟨n, hn⟩ := tseq_numbers.unbounded (3 * c)
  exact TPlan.gives (tseq n).hP hn

end RectangleCovers
