module

public import RectangleCovers.DelHubs

/-! # The first plan (Section 6.6)

Four rectangles: `[0, 2) × [0, 4)`, `[1, 4) × [1, 5)`, `[3, 6) × [2, 6)` and `[5, 7) × [3, 7)`. The first one is
early and the last one is late. In every state there is only one run. The hubs are the left side `0`, with the
leaves `4` and `6`, and the right side `7`, with the leaves `1` and `3`.

The first plan of the paper has three rectangles. There, two of the four leaves are the right side of the early
rectangle and the left side of the late one, which `lo_ne` and `hi_ne` in `HubsGood` exclude. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- the left sides -/
def startL : Bool × Bool → ℤ
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 3
  | (true, true) => 5
/-- the right sides -/
def startR : Bool × Bool → ℤ
  | (false, false) => 2
  | (false, true) => 4
  | (true, false) => 6
  | (true, true) => 7
/-- the starts -/
def startS : Bool × Bool → ℤ
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3
/-- the ends -/
def startE : Bool × Bool → ℤ
  | (false, false) => 4
  | (false, true) => 5
  | (true, false) => 6
  | (true, true) => 7

/-- the first plan; the names of its rectangles are the pairs of truth values -/
def tstart : TPlan where
  I := Bool × Bool
  O := Unit
  l := startL
  r := startR
  s := startS
  e := startE
  ear := fun _ => (false, false)
  lat := fun _ => (true, true)
  M := 8
  T := 7

/-- the cells of its region -/
theorem mem_tstart {x y : ℤ} : (x, y) ∈ tstart.region ↔ ((0 ≤ x ∧ x < 2) ∧ 0 ≤ y ∧ y < 4) ∨ ((1 ≤ x ∧ x < 4) ∧ 1 ≤ y ∧ y < 5) ∨
    ((3 ≤ x ∧ x < 6) ∧ 2 ≤ y ∧ y < 6) ∨ ((5 ≤ x ∧ x < 7) ∧ 3 ≤ y ∧ y < 7) := by
  rw [TPlan.mem_region]
  constructor
  · rintro ⟨i, h⟩
    have h' : (startL i ≤ x ∧ x < startR i) ∧ startS i ≤ y ∧ y < startE i := h
    rcases i with ⟨_ | _, _ | _⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr h'))
  · rintro (h | h | h | h)
    · exact ⟨(false, false), h⟩
    · exact ⟨(false, true), h⟩
    · exact ⟨(true, false), h⟩
    · exact ⟨(true, true), h⟩

theorem trun {y a b : ℤ} (hab : a < b) (h1 : ∀ x, a ≤ x → x < b → (x, y) ∈ tstart.region) (h2 : (a - 1, y) ∉ tstart.region)
    (h3 : (b, y) ∉ tstart.region) : RowRun tstart.region y a b := ⟨hab, h1, h2, h3⟩

theorem trun0 : RowRun tstart.region 0 0 2 :=
  trun (by omega) (fun x h1 h2 => mem_tstart.2 (by omega)) (fun h => by have := mem_tstart.1 h; omega)
    (fun h => by have := mem_tstart.1 h; omega)
theorem trun1 : RowRun tstart.region 1 0 4 :=
  trun (by omega) (fun x h1 h2 => mem_tstart.2 (by omega)) (fun h => by have := mem_tstart.1 h; omega)
    (fun h => by have := mem_tstart.1 h; omega)
theorem trun2 : RowRun tstart.region 2 0 6 :=
  trun (by omega) (fun x h1 h2 => mem_tstart.2 (by omega)) (fun h => by have := mem_tstart.1 h; omega)
    (fun h => by have := mem_tstart.1 h; omega)
theorem trun3 : RowRun tstart.region 3 0 7 :=
  trun (by omega) (fun x h1 h2 => mem_tstart.2 (by omega)) (fun h => by have := mem_tstart.1 h; omega)
    (fun h => by have := mem_tstart.1 h; omega)
theorem trun4 : RowRun tstart.region 4 1 7 :=
  trun (by omega) (fun x h1 h2 => mem_tstart.2 (by omega)) (fun h => by have := mem_tstart.1 h; omega)
    (fun h => by have := mem_tstart.1 h; omega)
theorem trun5 : RowRun tstart.region 5 3 7 :=
  trun (by omega) (fun x h1 h2 => mem_tstart.2 (by omega)) (fun h => by have := mem_tstart.1 h; omega)
    (fun h => by have := mem_tstart.1 h; omega)
theorem trun6 : RowRun tstart.region 6 5 7 :=
  trun (by omega) (fun x h1 h2 => mem_tstart.2 (by omega)) (fun h => by have := mem_tstart.1 h; omega)
    (fun h => by have := mem_tstart.1 h; omega)

/-- There are no other runs than `trun0`, ..., `trun6`. -/
theorem truns {y a b : ℤ} (h : RowRun tstart.region y a b) : (y = 0 ∧ a = 0 ∧ b = 2) ∨ (y = 1 ∧ a = 0 ∧ b = 4) ∨
    (y = 2 ∧ a = 0 ∧ b = 6) ∨ (y = 3 ∧ a = 0 ∧ b = 7) ∨ (y = 4 ∧ a = 1 ∧ b = 7) ∨ (y = 5 ∧ a = 3 ∧ b = 7) ∨
    (y = 6 ∧ a = 5 ∧ b = 7) := by
  have h1 := mem_tstart.1 (h.mem a le_rfl h.lt)
  have h2 : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by omega
  rcases h2 with e | e | e | e | e | e | e <;> subst e
  · have h3 := h.unique le_rfl h.lt trun0 (by omega) (by omega)
    omega
  · have h3 := h.unique le_rfl h.lt trun1 (by omega) (by omega)
    omega
  · have h3 := h.unique le_rfl h.lt trun2 (by omega) (by omega)
    omega
  · have h3 := h.unique le_rfl h.lt trun3 (by omega) (by omega)
    omega
  · have h3 := h.unique le_rfl h.lt trun4 (by omega) (by omega)
    omega
  · have h3 := h.unique le_rfl h.lt trun5 (by omega) (by omega)
    omega
  · have h3 := h.unique le_rfl h.lt trun6 (by omega) (by omega)
    omega

/-- the private cell with the run `[0, 4)` -/
theorem tpriv1 : Priv tstart.region 3 1 0 4 := by
  refine ⟨trun1, by omega, by omega, fun y' a' b' r r1 r2 r3 => ?_⟩
  have h1 := truns r
  have h2 := mem_tstart.1 (r3 1 Finset.left_mem_uIcc (b' - 1) (by have := r.lt; omega) (by omega))
  omega
/-- the private cell with the run `[0, 6)` -/
theorem tpriv2 : Priv tstart.region 5 2 0 6 := by
  refine ⟨trun2, by omega, by omega, fun y' a' b' r r1 r2 r3 => ?_⟩
  have h1 := truns r
  have h2 := mem_tstart.1 (r3 2 Finset.left_mem_uIcc (b' - 1) (by have := r.lt; omega) (by omega))
  omega
/-- the private cell with the run `[1, 7)` -/
theorem tpriv3 : Priv tstart.region 1 4 1 7 := by
  refine ⟨trun4, by omega, by omega, fun y' a' b' r r1 r2 r3 => ?_⟩
  have h1 := truns r
  have h2 := mem_tstart.1 (r3 4 Finset.left_mem_uIcc a' le_rfl r.lt)
  omega
/-- the private cell with the run `[3, 7)` -/
theorem tpriv4 : Priv tstart.region 3 5 3 7 := by
  refine ⟨trun5, by omega, by omega, fun y' a' b' r r1 r2 r3 => ?_⟩
  have h1 := truns r
  have h2 := mem_tstart.1 (r3 5 Finset.left_mem_uIcc a' le_rfl r.lt)
  omega

theorem tstart_conn : ∀ i j, Relation.ReflTransGen tstart.Meet i j := by
  have m1 : tstart.Meet (false, false) (false, true) :=
    show (0 : ℤ) < 4 ∧ (1 : ℤ) < 2 ∧ (0 : ℤ) < 5 ∧ (1 : ℤ) < 4 by omega
  have m2 : tstart.Meet (false, true) (true, false) :=
    show (1 : ℤ) < 6 ∧ (3 : ℤ) < 4 ∧ (1 : ℤ) < 6 ∧ (2 : ℤ) < 5 by omega
  have m3 : tstart.Meet (true, false) (true, true) :=
    show (3 : ℤ) < 7 ∧ (5 : ℤ) < 6 ∧ (2 : ℤ) < 7 ∧ (3 : ℤ) < 6 by omega
  have p1 := Relation.ReflTransGen.single m1
  have p2 := p1.tail m2
  have p3 := p2.tail m3
  have all : ∀ i, Relation.ReflTransGen tstart.Meet (false, false) i := by
    rintro ⟨_ | _, _ | _⟩
    · exact Relation.ReflTransGen.refl
    · exact p1
    · exact p2
    · exact p3
  exact fun i j => (TPlan.meet_path_symm (all i)).trans (all j)

/-- The first plan is a two-sided plan. -/
theorem tstart_good : tstart.Good where
  lr := by rintro ⟨_ | _, _ | _⟩ <;> decide
  se := by rintro ⟨_ | _, _ | _⟩ <;> decide
  Ml := by rintro ⟨_ | _, _ | _⟩ <;> decide
  rM := by rintro ⟨_ | _, _ | _⟩ <;> decide
  s0 := by rintro ⟨_ | _, _ | _⟩ <;> decide
  eT := by rintro ⟨_ | _, _ | _⟩ <;> decide
  sides := by rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> decide
  events := by rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> decide
  s_ear := fun _ => rfl
  ear_of := by
    rintro ⟨_ | _, _ | _⟩ h
    · exact ⟨(), rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  e_lat := fun _ => rfl
  lat_of := by
    rintro ⟨_ | _, _ | _⟩ h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact ⟨(), rfl⟩
  wee := fun _ _ h => absurd rfl h
  wll := fun _ _ h => absurd rfl h
  wel := fun _ _ => Or.inl (show (2 : ℤ) < 5 by omega)
  conn := tstart_conn
  neO := ⟨()⟩

/-- the hubs `0` and `7`, and their four leaves -/
def hstart : tstart.Hubs where
  U := Bool
  V := Bool × Bool
  hub := fun v => v.1
  left := fun u => !u
  su := fun u => match u with
    | false => 0
    | true => 7
  sv := fun v => match v with
    | (false, false) => 4
    | (false, true) => 6
    | (true, false) => 1
    | (true, true) => 3
  x := fun v => match v with
    | (false, false) => 3
    | (false, true) => 5
    | (true, false) => 1
    | (true, true) => 3
  tau := fun v => match v with
    | (false, false) => 1
    | (false, true) => 2
    | (true, false) => 4
    | (true, true) => 5
  pm := fun _ => false
  qp := fun _ => true

/-- They satisfy all conditions on hubs and leaves. -/
theorem hstart_good : TPlan.HubsGood hstart where
  su_inj := by
    rintro (_ | _) (_ | _) h
    · rfl
    · exact absurd (show (0 : ℤ) = 7 from h) (by decide)
    · exact absurd (show (7 : ℤ) = 0 from h) (by decide)
    · rfl
  sv_inj := by
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h
    · rfl
    · exact absurd (show (4 : ℤ) = 6 from h) (by decide)
    · exact absurd (show (4 : ℤ) = 1 from h) (by decide)
    · exact absurd (show (4 : ℤ) = 3 from h) (by decide)
    · exact absurd (show (6 : ℤ) = 4 from h) (by decide)
    · rfl
    · exact absurd (show (6 : ℤ) = 1 from h) (by decide)
    · exact absurd (show (6 : ℤ) = 3 from h) (by decide)
    · exact absurd (show (1 : ℤ) = 4 from h) (by decide)
    · exact absurd (show (1 : ℤ) = 6 from h) (by decide)
    · rfl
    · exact absurd (show (1 : ℤ) = 3 from h) (by decide)
    · exact absurd (show (3 : ℤ) = 4 from h) (by decide)
    · exact absurd (show (3 : ℤ) = 6 from h) (by decide)
    · exact absurd (show (3 : ℤ) = 1 from h) (by decide)
    · rfl
  suv := by
    rintro (_ | _) ⟨_ | _, _ | _⟩
    · exact show (0 : ℤ) ≠ 4 by decide
    · exact show (0 : ℤ) ≠ 6 by decide
    · exact show (0 : ℤ) ≠ 1 by decide
    · exact show (0 : ℤ) ≠ 3 by decide
    · exact show (7 : ℤ) ≠ 4 by decide
    · exact show (7 : ℤ) ≠ 6 by decide
    · exact show (7 : ℤ) ≠ 1 by decide
    · exact show (7 : ℤ) ≠ 3 by decide
  su_mem := by
    rintro (_ | _)
    · exact show -(8 : ℤ) < 0 ∧ (0 : ℤ) < 8 by decide
    · exact show -(8 : ℤ) < 7 ∧ (7 : ℤ) < 8 by decide
  priv := by
    rintro ⟨_ | _, _ | _⟩
    · exact tpriv1
    · exact tpriv2
    · exact tpriv3
    · exact tpriv4
  lo_ne := by
    rintro ⟨_ | _, _ | _⟩ o
    · exact show (0 : ℤ) ≠ 5 by decide
    · exact show (0 : ℤ) ≠ 5 by decide
    · exact show (1 : ℤ) ≠ 5 by decide
    · exact show (3 : ℤ) ≠ 5 by decide
  hi_ne := by
    rintro ⟨_ | _, _ | _⟩ o
    · exact show (4 : ℤ) ≠ 2 by decide
    · exact show (6 : ℤ) ≠ 2 by decide
    · exact show (7 : ℤ) ≠ 2 by decide
    · exact show (7 : ℤ) ≠ 2 by decide
  pm_left := fun _ => rfl
  pm_su := fun _ => rfl
  qp_left := fun _ => rfl
  qp_su := fun _ => rfl
  two := by
    show Fintype.card (Bool × Bool) = 2 * Fintype.card Bool
    rw [Fintype.card_prod, Fintype.card_bool]

end RectangleCovers
