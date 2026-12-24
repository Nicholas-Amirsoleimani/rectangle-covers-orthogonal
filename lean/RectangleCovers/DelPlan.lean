module

public import RectangleCovers.DelCells
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max

/-! # Two-sided plans, and the step from `P` to `P'` (Sections 6.2 and 6.3)

The definitions of the second construction: two-sided plans (`TPlan`, `Good`, Definition 6.4), nodes (`Nodes`,
`NodesGood`, Definition 6.5), and the plan `P'` (`TPlan.step`). The lemmas only unfold these definitions.

As in `RectangleCovers.Plan`, sides and events are integers, not necessarily consecutive, and the rectangle `i` is
`[l i, r i) × [s i, e i)`. The construction differs from the paper in the following points.
* All early rectangles start at the same moment `0`, and all late rectangles end at the same moment `T`. So every
  row of the region is what the paper calls a middle state.
* There is a base copy `B_(i,j)` for every early rectangle `i` and every late rectangle `j`, and for every node
  `t` there are inserted copies `C_(t,i)` and `D_(t,j)`. The paper numbers the early and the late rectangles from
  left to right; then one base copy for every number and two inserted copies for every node are enough. Here no
  numbering is needed, but the number of copies is `A^2 + 2 A N` instead of `A + 2 N`. This does not change any of
  the quotients that the proof uses.
* The list `E` of Definition 6.5 is not a part of the data, see `Es` in `RectangleCovers.DelCount`. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- Finitely many rectangles `[l i, r i) × [s i, e i)`. For every `o`, the rectangle `ear o` is marked as early
and the rectangle `lat o` as late. -/
structure TPlan where
  /-- the names of the rectangles -/
  I : Type
  /-- the names of the early rectangles; the late ones have the same names -/
  O : Type
  [fI : Fintype I]
  [fO : Fintype O]
  /-- left side -/
  l : I → ℤ
  /-- right side -/
  r : I → ℤ
  /-- start -/
  s : I → ℤ
  /-- end -/
  e : I → ℤ
  /-- the early rectangle with the name `o` -/
  ear : O → I
  /-- the late rectangle with the name `o` -/
  lat : O → I
  /-- in a two-sided plan all sides lie strictly between `-M` and `M` -/
  M : ℤ
  /-- in a two-sided plan all events lie in `[0, T]` -/
  T : ℤ

attribute [instance] TPlan.fI TPlan.fO

namespace TPlan
variable (P : TPlan)

/-- the left side of the early rectangle `o` -/
def pE (o : P.O) : ℤ := P.l (P.ear o)
/-- the right side of the early rectangle `o` -/
def qE (o : P.O) : ℤ := P.r (P.ear o)
/-- the left side of the late rectangle `o` -/
def pL (o : P.O) : ℤ := P.l (P.lat o)
/-- the right side of the late rectangle `o` -/
def qL (o : P.O) : ℤ := P.r (P.lat o)

/-- The rectangle `i` is active in state `σ`. (State `σ` belongs to row `σ` of the region.) -/
def Act (σ : ℤ) (i : P.I) : Prop := P.s i ≤ σ ∧ σ < P.e i

/-- The rectangles `i` and `j` overlap from left to right and from top to bottom. In a two-sided plan this means
that they have a common cell (`Meet.common` in `RectangleCovers.DelRegion`). -/
def Meet (i j : P.I) : Prop := P.l i < P.r j ∧ P.l j < P.r i ∧ P.s i < P.e j ∧ P.s j < P.e i

/-- The region of the plan: the union of its rectangles. -/
def region : Finset Cell := Finset.univ.biUnion fun i => box (P.l i) (P.r i) (P.s i) (P.e i)

/-- Two-sided plans (Definition 6.4). The window of an early or late rectangle is the interval from its left to
its right side, both included. -/
structure Good : Prop where
  /-- the left side comes before the right side -/
  lr : ∀ i, P.l i < P.r i
  /-- the start comes before the end -/
  se : ∀ i, P.s i < P.e i
  Ml : ∀ i, -P.M < P.l i
  rM : ∀ i, P.r i < P.M
  s0 : ∀ i, 0 ≤ P.s i
  eT : ∀ i, P.e i ≤ P.T
  /-- no left side is a right side -/
  sides : ∀ i j, P.l i ≠ P.r j
  /-- no start is an end -/
  events : ∀ i j, P.s i ≠ P.e j
  /-- (E2): the early rectangles start at `0` -/
  s_ear : ∀ o, P.s (P.ear o) = 0
  /-- (E2): no other rectangle starts at `0` -/
  ear_of : ∀ i, P.s i = 0 → ∃ o, P.ear o = i
  /-- (E2): the late rectangles end at `T` -/
  e_lat : ∀ o, P.e (P.lat o) = P.T
  /-- (E2): no other rectangle ends at `T` -/
  lat_of : ∀ i, P.e i = P.T → ∃ o, P.lat o = i
  /-- (E1): the windows of two early rectangles are disjoint -/
  wee : ∀ o o', o ≠ o' → P.qE o < P.pE o' ∨ P.qE o' < P.pE o
  /-- (E1): the windows of two late rectangles are disjoint -/
  wll : ∀ o o', o ≠ o' → P.qL o < P.pL o' ∨ P.qL o' < P.pL o
  /-- (E1): the window of an early rectangle and the window of a late one are disjoint -/
  wel : ∀ o o', P.qE o < P.pL o' ∨ P.qL o' < P.pE o
  /-- any two rectangles are joined by a chain in which consecutive rectangles have a common cell -/
  conn : ∀ i j, Relation.ReflTransGen P.Meet i j
  /-- there is an early rectangle, and so there is a late one -/
  neO : Nonempty P.O

/-- The nodes: for every name `t` an interval `[c t, rho t)` and a cell `(u t, tau t)`. -/
structure Nodes where
  /-- the names of the nodes -/
  N : Type
  [fN : Fintype N]
  /-- the left side `c_t` of the node -/
  c : N → ℤ
  /-- the right side `ρ_t` of the node -/
  rho : N → ℤ
  /-- the column of the private cell that is chosen for the node -/
  u : N → ℤ
  /-- the state `τ_t` of this cell -/
  tau : N → ℤ

attribute [instance] Nodes.fN

variable {P} in
/-- The conditions on the nodes in Definition 6.5, without the one that the nodes belong to the list `E`. -/
structure NodesGood (S : Nodes) : Prop where
  /-- different nodes have different left sides -/
  c_inj : ∀ t t', S.c t = S.c t' → t = t'
  /-- different nodes have different right sides -/
  rho_inj : ∀ t t', S.rho t = S.rho t' → t = t'
  /-- `(u_t, τ_t)` is a private cell, and `[c_t, ρ_t)` is its run -/
  priv : ∀ t, Priv P.region (S.u t) (S.tau t) (S.c t) (S.rho t)
  /-- there is a node -/
  neN : Nonempty S.N

/-! ## The step: positions

The sides of `P'` are words of four digits, ordered like words in a dictionary, and every word is written as one
integer (`pos`). A digit is an integer strictly between `-H` and `H`.
* The side `y` of the base copy `B_(i,j)` is `(pE i, pL j, y, 0)`. The words that begin with `pE i` and `pL j`
  form the block of `B_(i,j)`.
* The side `y` of the inserted copy `C_(t,i)` is `(pE i, pL j, ρ_t, *)` if `y` lies in the window of the late
  rectangle `j`. The last digit is `-1` for `y = pL j` and `y - pL j` for the other `y`. So the first side of the
  window comes directly before the side `ρ_t` of `B_(i,j)`, and the other ones come directly after it, as in the
  paper. If `y` lies in the window of no late rectangle, the side is `(pE i, g, ρ_t, y)`, where `g` is the last
  right side `qL o` before `y`. Then it lies in no block.
* The side `y` of the inserted copy `D_(t,j)` is `(pE i, pL j, c_t, *)` if `y` lies in the window of the early
  rectangle `i`. The last digit is `1` for `y = qE i` and `y - qE i` for the other `y`. So the last side of the
  window comes directly after the side `c_t` of `B_(i,j)`, and the other ones come directly before it. If `y` lies
  in the window of no early rectangle, the side is `(g, pL j, c_t, y)`, where `g` is the last right side `qE o`
  before `y`. -/

/-- digits lie strictly between `-H` and `H` -/
def H : ℤ := 2 * P.M + 2
/-- the base of the number system: there are fewer than `L` digits -/
def L : ℤ := 2 * P.H
/-- the word `(a, b, c, w)` as one integer -/
def pos (a b c w : ℤ) : ℤ := ((a * P.L + b) * P.L + c) * P.L + w

open Classical in
/-- the largest one of the numbers `q o` with `q o ≤ y`, and `-M` if there is none -/
def gap (q : P.O → ℤ) (y : ℤ) : ℤ :=
  (insert (-P.M) ((Finset.univ.filter fun o => q o ≤ y).image q)).max' (Finset.insert_nonempty _ _)

open Classical in
/-- Two digits for `y`. If `y` lies in the window of `o`, that is, if `W o y` holds, they are `p o` and `w o y`.
If `y` lies in no window, they are the gap in which `y` lies and `y` itself. -/
def wdig (W : P.O → ℤ → Prop) (p q : P.O → ℤ) (w : P.O → ℤ → ℤ) (y : ℤ) : ℤ × ℤ :=
  if h : ∃ o, W o y then (p h.choose, w h.choose y) else (P.gap q y, y)

/-- the second and the fourth digit of the side `y` of a copy `C_(t,i)` -/
def sC : ℤ → ℤ × ℤ :=
  P.wdig (fun o y => P.pL o ≤ y ∧ y ≤ P.qL o) P.pL P.qL (fun o y => if y = P.pL o then -1 else y - P.pL o)
/-- the second and the fourth digit of the column `y` of a copy `C_(t,i)`, see `phi` -/
def cC : ℤ → ℤ × ℤ :=
  P.wdig (fun o y => P.pL o ≤ y ∧ y < P.qL o) P.pL P.qL (fun o y => y - P.pL o)
/-- the first and the fourth digit of the side `y` of a copy `D_(t,j)` -/
def sD : ℤ → ℤ × ℤ :=
  P.wdig (fun o y => P.pE o ≤ y ∧ y ≤ P.qE o) P.pE P.qE (fun o y => if y = P.qE o then 1 else y - P.qE o)
/-- the first and the fourth digit of the column `y` of a copy `D_(t,j)`, see `phi` -/
def cD : ℤ → ℤ × ℤ :=
  P.wdig (fun o y => P.pE o ≤ y ∧ y < P.qE o) P.pE P.qE (fun o y => y - P.qE o)

variable (S : Nodes)

/-- The names of the inserted copies: `inl (t, i)` is `C_(t,i)`, and `inr (t, j)` is `D_(t,j)`. -/
abbrev Ins : Type := (S.N × P.O) ⊕ (S.N × P.O)
/-- The names of all copies: `inl (i, j)` is the base copy `B_(i,j)`. -/
abbrev Copy : Type := (P.O × P.O) ⊕ P.Ins S

/-- the side `y` of `P` in the copy `k` -/
def xK : P.Copy S → ℤ → ℤ
  | Sum.inl (i, j), y => P.pos (P.pE i) (P.pL j) y 0
  | Sum.inr (Sum.inl (t, i)), y => P.pos (P.pE i) (P.sC y).1 (S.rho t) (P.sC y).2
  | Sum.inr (Sum.inr (t, j)), y => P.pos (P.sD y).1 (P.pL j) (S.c t) (P.sD y).2

/-- The column `φ_K(y)` of `P'` that stands for the column `y` of `P` in the copy `K = k` (Section 6.5, "Columns
of the copies"). -/
def phi : P.Copy S → ℤ → ℤ
  | Sum.inl (i, j), y => P.pos (P.pE i) (P.pL j) y (2 * P.M + 1)
  | Sum.inr (Sum.inl (t, i)), y => P.pos (P.pE i) (P.cC y).1 (S.rho t) (P.cC y).2
  | Sum.inr (Sum.inr (t, j)), y => P.pos (P.cD y).1 (P.pL j) (S.c t) (P.cD y).2

/-! ## The step: moments

The base copies run at the same time: the event `y` happens in all of them at the moment `(y + 1) * W`. While they
are in the state `τ_t`, the inserted copies of the node `t` run one after the other, and the copies `C_(t,i)` run
before the copies `D_(t,j)`. An inserted copy `κ` passes its event `y`, `0 < y < T`, at the moment `beta κ + y`.
Its events `0`, the starts of its early rectangles, happen at the moment `0`, and its events `T`, the ends of its
late rectangles, at the last moment `T'`. -/

/-- A number for every inserted copy. The copies `C_(t,i)` have smaller numbers than the copies `D_(t,j)`. -/
def num : P.Ins S → ℕ
  | Sum.inl x => (Fintype.equivFin (S.N × P.O) x : ℕ)
  | Sum.inr x => Fintype.card (S.N × P.O) + (Fintype.equivFin (S.N × P.O) x : ℕ)

/-- how long the base copies stay in one state -/
def W : ℤ := P.T * (2 * (Fintype.card (S.N × P.O) : ℤ) + 2)

/-- the state of the base copies in which the inserted copy runs -/
def tauI : P.Ins S → ℤ
  | Sum.inl x => S.tau x.1
  | Sum.inr x => S.tau x.1

/-- The moment at which the period of the inserted copy `κ` begins. At the moment `beta κ + y` it is in state `y`,
for `0 ≤ y < T`. -/
def beta (κ : P.Ins S) : ℤ := (P.tauI S κ + 1) * P.W S + P.T * ((P.num S κ : ℤ) + 1)

/-- the last moment of `P'` -/
def T' : ℤ := (P.T + 2) * P.W S

/-- the moment at which the event `y` of `P` happens in the copy `k` -/
def tK : P.Copy S → ℤ → ℤ
  | Sum.inl _, y => (y + 1) * P.W S
  | Sum.inr κ, y => if y ≤ 0 then 0 else if P.T ≤ y then P.T' S else P.beta S κ + y

/-- the state of `P` in which the copy `k` is at the moment `s`; this is `κ_K(s)` in the paper -/
def st : P.Copy S → ℤ → ℤ
  | Sum.inl _, s => s / P.W S - 1
  | Sum.inr κ, s => max 0 (min (P.T - 1) (s - P.beta S κ))

/-- The plan `P'` (Section 6.3). Its rectangles are the copies of the rectangles of `P`. Its early rectangles are
the copies of early rectangles in the inserted copies, and its late rectangles are the copies of late rectangles
in the inserted copies. -/
def step : TPlan where
  I := P.Copy S × P.I
  O := P.Ins S × P.O
  l := fun x => P.xK S x.1 (P.l x.2)
  r := fun x => P.xK S x.1 (P.r x.2)
  s := fun x => P.tK S x.1 (P.s x.2)
  e := fun x => P.tK S x.1 (P.e x.2)
  ear := fun x => (Sum.inr x.1, P.ear x.2)
  lat := fun x => (Sum.inr x.1, P.lat x.2)
  M := P.L ^ 4
  T := P.T' S

/-- the rectangle `i` in the copy `k` -/
def nI (k : P.Copy S) (i : P.I) : (P.step S).I := (k, i)

theorem l_nI (k i) : (P.step S).l (P.nI S k i) = P.xK S k (P.l i) := rfl
theorem r_nI (k i) : (P.step S).r (P.nI S k i) = P.xK S k (P.r i) := rfl
theorem s_nI (k i) : (P.step S).s (P.nI S k i) = P.tK S k (P.s i) := rfl
theorem e_nI (k i) : (P.step S).e (P.nI S k i) = P.tK S k (P.e i) := rfl
theorem pE_step (κ o) : (P.step S).pE (κ, o) = P.xK S (Sum.inr κ) (P.pE o) := rfl
theorem qE_step (κ o) : (P.step S).qE (κ, o) = P.xK S (Sum.inr κ) (P.qE o) := rfl
theorem pL_step (κ o) : (P.step S).pL (κ, o) = P.xK S (Sum.inr κ) (P.pL o) := rfl
theorem qL_step (κ o) : (P.step S).qL (κ, o) = P.xK S (Sum.inr κ) (P.qL o) := rfl

/-! ## The numbers of rectangles -/

/-- the number of copies, `A^2 + 2 A N` -/
def copies : ℕ := Fintype.card P.O * Fintype.card P.O + 2 * (Fintype.card S.N * Fintype.card P.O)

/-- This is the number of names in `Copy`. -/
theorem card_Copy : Fintype.card (P.Copy S) = P.copies S := by
  show Fintype.card ((P.O × P.O) ⊕ ((S.N × P.O) ⊕ (S.N × P.O))) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  unfold copies
  omega

/-- `k' = (A^2 + 2 A N) k` -/
theorem card_step_I : Fintype.card (P.step S).I = P.copies S * Fintype.card P.I :=
  (Fintype.card_prod (P.Copy S) P.I).trans (congrArg (· * Fintype.card P.I) (P.card_Copy S))

/-- `A' = 2 N A^2` -/
theorem card_step_O : Fintype.card (P.step S).O = 2 * (Fintype.card S.N * Fintype.card P.O) * Fintype.card P.O := by
  refine (Fintype.card_prod (P.Ins S) P.O).trans (congrArg (· * Fintype.card P.O) ?_)
  show Fintype.card ((S.N × P.O) ⊕ (S.N × P.O)) = _
  rw [Fintype.card_sum, Fintype.card_prod]
  omega

end TPlan
end RectangleCovers
