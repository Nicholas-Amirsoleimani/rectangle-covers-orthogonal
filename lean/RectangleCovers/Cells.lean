module

public import RectangleCovers.Boxes
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Linarith

/-! # Runs of a region, and the lower bound for Partition/Extend (Section 2)

`card_le_pBar` is the inequality (2.1) of the paper: `p̄(R)` is at least the number of different sets of columns
of runs of `R`. The proofs of Theorems 1.1 and 5.1 use nothing else about the heuristic. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- The columns `a, ..., b - 1` are a run of `R` in row `y`: a maximal set of consecutive cells of `R` in this
row. -/
structure RowRun (R : Finset Cell) (y a b : ℤ) : Prop where
  lt : a < b
  mem : ∀ x, a ≤ x → x < b → (x, y) ∈ R
  left : (a - 1, y) ∉ R
  right : (b, y) ∉ R

/-- Let `y` and `y'` be consecutive rows, and let the common side of `(x, y)` and `(x, y')` not be cut. If both
rows belong to `R` from column `x` to column `u`, then they agree in the columns `u - 1` and `u + 1`. -/
theorem agree {R : Finset Cell} {x y y' : ℤ} (h4 : y' = y + 1 ∨ y = y' + 1) (h5 : ¬ Cut R x (min y y')) (u : ℤ)
    (hu : ∀ z ∈ Finset.uIcc x u, (z, y) ∈ R ∧ (z, y') ∈ R) :
    ((u - 1, y) ∈ R ↔ (u - 1, y') ∈ R) ∧ ((u + 1, y) ∈ R ↔ (u + 1, y') ∈ R) := by
  rcases h4 with h4 | h4
  · have e : min y y' = y := by omega
    rw [e] at h5
    subst h4
    by_contra hn
    exact h5 ⟨u, hu, not_and_or.1 hn⟩
  · have e : min y y' = y' := by omega
    rw [e] at h5
    subst h4
    by_contra hn
    refine h5 ⟨u, fun z hz => ⟨(hu z hz).2, (hu z hz).1⟩, ?_⟩
    rcases not_and_or.1 hn with h | h
    · exact Or.inl fun e => h e.symm
    · exact Or.inr fun e => h e.symm

/-- Let a run pass through `(x, y)`, let `(x, y')` be a cell of `R` in the row above or below, and let the common
side of these two cells not be cut. Then the row `y'` has a run with the same columns. -/
theorem RowRun.of_not_cut {R : Finset Cell} {x y y' a b : ℤ} (h : RowRun R y a b) (h1 : a ≤ x) (h2 : x < b)
    (h3 : (x, y') ∈ R) (h4 : y' = y + 1 ∨ y = y' + 1) (h5 : ¬ Cut R x (min y y')) : RowRun R y' a b := by
  have hr : ∀ (n : ℕ) (z : ℤ), x ≤ z → z ≤ x + n → z < b → (z, y') ∈ R := by
    intro n
    induction n with
    | zero =>
      intro z z1 z2 _
      have e : z = x := by omega
      rw [e]; exact h3
    | succ n ih =>
      intro z z1 z2 z3
      by_cases hz : z ≤ x + n
      · exact ih z z1 hz z3
      · have h6 := (agree h4 h5 (z - 1) fun w hw => by
          have hw' := Finset.mem_uIcc'.1 hw
          exact ⟨h.mem w (by omega) (by omega), ih w (by omega) (by omega) (by omega)⟩).2
        rw [sub_add_cancel] at h6
        exact h6.1 (h.mem z (by omega) z3)
  have hl : ∀ (n : ℕ) (z : ℤ), z ≤ x → x - n ≤ z → a ≤ z → (z, y') ∈ R := by
    intro n
    induction n with
    | zero =>
      intro z z1 z2 _
      have e : z = x := by omega
      rw [e]; exact h3
    | succ n ih =>
      intro z z1 z2 z3
      by_cases hz : x - n ≤ z
      · exact ih z z1 hz z3
      · have h6 := (agree h4 h5 (z + 1) fun w hw => by
          have hw' := Finset.mem_uIcc'.1 hw
          exact ⟨h.mem w (by omega) (by omega), ih w (by omega) (by omega) (by omega)⟩).1
        rw [add_sub_cancel_right] at h6
        exact h6.1 (h.mem z z3 (by omega))
  have full : ∀ z, a ≤ z → z < b → (z, y') ∈ R := by
    intro z z1 z2
    rcases le_total x z with h6 | h6
    · exact hr (z - x).toNat z h6 (by omega) z2
    · exact hl (x - z).toNat z h6 (by omega) z1
  have both : ∀ u, a ≤ u → u < b → ∀ z ∈ Finset.uIcc x u, (z, y) ∈ R ∧ (z, y') ∈ R := by
    intro u u1 u2 z hz
    have hz' := Finset.mem_uIcc'.1 hz
    exact ⟨h.mem z (by omega) (by omega), full z (by omega) (by omega)⟩
  have hab := h.lt
  refine ⟨h.lt, full, ?_, ?_⟩
  · intro h6
    exact h.left ((agree h4 h5 a (both a le_rfl h.lt)).1.2 h6)
  · intro h6
    have h7 := (agree h4 h5 (b - 1) (both (b - 1) (by omega) (by omega))).2
    rw [sub_add_cancel] at h7
    exact h.right (h7.2 h6)

/-- Linked cells lie in runs with the same columns. -/
theorem RowRun.linked {R : Finset Cell} {p q : Cell} {a b : ℤ} (h : RowRun R p.2 a b) (h1 : a ≤ p.1)
    (h2 : p.1 < b) (h3 : Linked R p q) : RowRun R q.2 a b ∧ a ≤ q.1 ∧ q.1 < b := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨_, hq, hn, hc⟩ := h3
  have h' : RowRun R y a b := h
  have h1' : a ≤ x := h1
  have h2' : x < b := h2
  show RowRun R y' a b ∧ a ≤ x' ∧ x' < b
  rcases hn with ⟨e, e'⟩ | ⟨e, e'⟩
  · have e1 : y = y' := e
    have e2 : x' = x + 1 ∨ x = x' + 1 := e'
    subst e1
    refine ⟨h', ?_, ?_⟩
    · by_contra h4
      have h5 : x' = a - 1 := by omega
      rw [h5] at hq
      exact h'.left hq
    · by_contra h4
      have h5 : x' = b := by omega
      rw [h5] at hq
      exact h'.right hq
  · have e1 : x = x' := e
    have e2 : y' = y + 1 ∨ y = y' + 1 := e'
    subst e1
    exact ⟨h'.of_not_cut h1' h2' hq e2 (hc rfl), h1', h2'⟩

/-- The columns of a piece of the partition are the columns of a run. -/
theorem RowRun.cols_piece {R : Finset Cell} {y a b : ℤ} (h : RowRun R y a b) :
    (∀ q ∈ piece R (a, y), a ≤ q.1 ∧ q.1 < b) ∧ ∀ x, a ≤ x → x < b → (x, y) ∈ piece R (a, y) := by
  constructor
  · intro q hq
    have h1 : Relation.ReflTransGen (Linked R) (a, y) q := hq
    have h2 : RowRun R q.2 a b ∧ a ≤ q.1 ∧ q.1 < b := by
      induction h1 with
      | refl => exact ⟨h, le_rfl, h.lt⟩
      | tail h3 h4 ih =>
        obtain ⟨i1, i2, i3⟩ := ih h3
        exact i1.linked i2 i3 h4
    exact h2.2
  · intro x h1 h2
    show Relation.ReflTransGen (Linked R) (a, y) (x, y)
    refine path_int (r := Linked R) (fun z => (z, y)) (a := a) (b := b) ?_ le_rfl h.lt h1 h2
    intro z z1 z2
    have m1 : (z, y) ∈ R := h.mem z z1 (by omega)
    have m2 : (z + 1, y) ∈ R := h.mem (z + 1) (by omega) z2
    refine ⟨⟨m1, m2, Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩, ⟨m2, m1, Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩⟩
    · intro e
      have e' : z = z + 1 := e
      omega
    · intro e
      have e' : z + 1 = z := e
      omega

/-- Extending does not change the columns. -/
theorem RowRun.cols_extend {R : Finset Cell} {y a b : ℤ} (h : RowRun R y a b) (x : ℤ) :
    (∃ q ∈ extend R (piece R (a, y)), q.1 = x) ↔ a ≤ x ∧ x < b := by
  obtain ⟨c1, c2⟩ := h.cols_piece
  constructor
  · rintro ⟨q, ⟨⟨p, hp, e⟩, _⟩, rfl⟩
    rw [← e]
    exact c1 p hp
  · rintro ⟨h1, h2⟩
    refine ⟨(x, y), ⟨⟨(x, y), c2 x h1 h2, rfl⟩, (a, y), c2 a le_rfl h.lt, ?_⟩, rfl⟩
    intro y₁ hy p' hp'
    have hy' : y₁ ∈ Finset.uIcc y y := hy
    have e := Finset.mem_uIcc'.1 hy'
    have e' : y₁ = y := by omega
    rw [e']
    exact h.mem p'.1 (c1 p' hp').1 (c1 p' hp').2

/-- **The inequality (2.1).** If every pair in `S` is a run in some row of `R`, then `p̄(R)` is at least the number
of elements of `S`. -/
theorem card_le_pBar {R : Finset Cell} (S : Finset (ℤ × ℤ)) (h : ∀ z ∈ S, ∃ y, RowRun R y z.1 z.2) :
    S.card ≤ pBar R := by
  classical
  have h' : ∀ z : ℤ × ℤ, ∃ y, z ∈ S → RowRun R y z.1 z.2 := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨y, hy⟩ := h z hz
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h1 => absurd h1 hz⟩
  choose y hy using h'
  refine Finset.card_le_card_of_injOn (fun z => extend R (piece R (z.1, y z))) ?_ ?_
  · intro z hz
    exact Finset.mem_image.2 ⟨(z.1, y z), (hy z hz).mem z.1 le_rfl (hy z hz).lt, rfl⟩
  · intro z hz z' hz' e
    have r1 := hy z hz
    have r2 := hy z' hz'
    have e1 : extend R (piece R (z.1, y z)) = extend R (piece R (z'.1, y z')) := e
    have key : ∀ x, (z.1 ≤ x ∧ x < z.2) ↔ (z'.1 ≤ x ∧ x < z'.2) := by
      intro x
      rw [← r1.cols_extend x, ← r2.cols_extend x, e1]
    have k1 := key z.1
    have k2 := key z'.1
    have k3 := key (z.2 - 1)
    have k4 := key (z'.2 - 1)
    have l1 := r1.lt
    have l2 := r2.lt
    exact Prod.ext (by omega) (by omega)

end RectangleCovers
