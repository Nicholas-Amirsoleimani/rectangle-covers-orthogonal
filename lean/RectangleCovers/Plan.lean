module

public import RectangleCovers.Statement
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Union

/-! # Plans, and the step from `P` to `P'` (Section 3)

The definitions of the construction: plans and their runs, admissible plans (`Good`,
Definition 3.2), the plan `P'` (`Plan.step`), and the plans `P₀, P₁, P₂, ...` (`plans`). The lemmas
only unfold these definitions.

The paper describes a plan by two linear orders. Here the sides and the events are integers, not
necessarily consecutive, and the rectangle `i` is `[l i, r i) × [s i, e i)`. A comparison in one of the two
orders becomes an inequality between integers. Gaps between the numbers only repeat rows and columns of the
region. The paper numbers the open rectangles and writes `p_j`, `q_j`, `B_j` and `x_j`; here the index is the open
rectangle `o` itself: `p_o`, `q_o`, `B_o`, `x_o`. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- A marked plan: finitely many rectangles `[l i, r i) × [s i, e i)`, some of them marked as nodes and some
as open. -/
structure Plan where
  /-- the names of the rectangles -/
  I : Type
  /-- the names of the nodes -/
  N : Type
  /-- the names of the open rectangles -/
  O : Type
  [fI : Fintype I]
  [fN : Fintype N]
  [fO : Fintype O]
  /-- left side -/
  l : I → ℤ
  /-- right side -/
  r : I → ℤ
  /-- start -/
  s : I → ℤ
  /-- end -/
  e : I → ℤ
  /-- the rectangle that belongs to a node -/
  node : N → I
  /-- the rectangle that belongs to the name of an open rectangle -/
  opn : O → I
  /-- in an admissible plan all sides and events lie in `[0, M)` -/
  M : ℤ
  /-- a state in which everything has happened except the ends of the open rectangles, see (H2) in `Good` -/
  E : ℤ

attribute [instance] Plan.fI Plan.fN Plan.fO

namespace Plan
variable (P : Plan)

/-- `p_o`, the left side of the open rectangle `o` -/
def p (o : P.O) : ℤ := P.l (P.opn o)
/-- `q_o`, the right side of the open rectangle `o` -/
def q (o : P.O) : ℤ := P.r (P.opn o)
/-- `ρ_t`, the right side of the node `t` -/
def rho (t : P.N) : ℤ := P.r (P.node t)
/-- `τ_t`, the start of the node `t` -/
def tau (t : P.N) : ℤ := P.s (P.node t)

/-- The rectangle `i` is active in state `σ`. (State `σ` belongs to row `σ` of the region.) -/
def Act (σ : ℤ) (i : P.I) : Prop := P.s i ≤ σ ∧ σ < P.e i

/-- `(a, b)` is a run in state `σ`. The paper joins the active intervals into classes, by chains of overlapping
intervals. Here the same is said without chains, by four conditions on the active rectangles. -/
structure Run (σ a b : ℤ) : Prop where
  lt : a < b
  /-- some active rectangle begins at `a` -/
  left : ∃ i, P.Act σ i ∧ P.l i = a
  /-- some active rectangle ends at `b` -/
  right : ∃ i, P.Act σ i ∧ P.r i = b
  /-- every active rectangle lies in `[a, b)`, or at least one column separates it from `[a, b)` -/
  apart : ∀ i, P.Act σ i → P.r i < a ∨ b < P.l i ∨ (a ≤ P.l i ∧ P.r i ≤ b)
  /-- where an active rectangle in `[a, b)` ends before `b`, another active rectangle goes on -/
  join : ∀ i, P.Act σ i → a ≤ P.l i → P.r i < b → ∃ j, P.Act σ j ∧ P.l j < P.r i ∧ P.r i < P.r j

/-- The rectangles `i` and `j` overlap from left to right and from top to bottom. In an admissible plan this
means that they have a common cell (`Meet.common` in `RectangleCovers.Region`). -/
def Meet (i j : P.I) : Prop := P.l i < P.r j ∧ P.l j < P.r i ∧ P.s i < P.e j ∧ P.s j < P.e i

/-- The region of the plan: the union of its rectangles. -/
def region : Finset Cell := Finset.univ.biUnion fun i => box (P.l i) (P.r i) (P.s i) (P.e i)

open Classical in
/-- `D(P)`: all pairs that are a run in at least one state. (In an admissible plan the restriction to `[0, M)`
excludes nothing: `mem_D` in `RectangleCovers.Runs`.) -/
def D : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 P.M ×ˢ Finset.Ico 0 P.M).filter fun z => ∃ σ, P.Run σ z.1 z.2

/-- Admissible plans (Definition 3.2). The definition is wider than in the paper: condition (H4) is missing, a
node may be open, and sides or events may coincide as long as `sides`, `events`, `rho_inj` and `tau_inj`
hold. The proof needs no more than this. -/
structure Good : Prop where
  lr : ∀ i, P.l i < P.r i
  se : ∀ i, P.s i < P.e i
  l0 : ∀ i, 0 ≤ P.l i
  rM : ∀ i, P.r i < P.M
  s0 : ∀ i, 0 ≤ P.s i
  eM : ∀ i, P.e i < P.M
  /-- no left side is a right side -/
  sides : ∀ i j, P.l i ≠ P.r j
  /-- no start is an end -/
  events : ∀ i j, P.s i ≠ P.e j
  /-- different nodes have different right sides -/
  rho_inj : ∀ t u, P.rho t = P.rho u → t = u
  /-- different nodes have different starts -/
  tau_inj : ∀ t u, P.tau t = P.tau u → t = u
  /-- (H1): the windows `[p_o, q_o]` of different open rectangles are disjoint -/
  h1 : ∀ o o', o ≠ o' → P.q o < P.p o' ∨ P.q o' < P.p o
  /-- (H2), first part: in state `E` every rectangle has started -/
  h2s : ∀ i, P.s i ≤ P.E
  /-- (H2), second part: in state `E` every rectangle that is not open has ended -/
  h2e : ∀ i, (∀ o, P.opn o ≠ i) → P.e i ≤ P.E
  /-- (H2), third part: in state `E` no open rectangle has ended -/
  h2o : ∀ o, P.E < P.e (P.opn o)
  /-- (H3): just after the start of the node `t`, its right side is the right end of a run -/
  h3 : ∀ t, ∃ c, P.Run (P.tau t) c (P.rho t)
  /-- (H5): any two rectangles are joined by a chain in which consecutive rectangles have a common cell -/
  h5 : ∀ i j, Relation.ReflTransGen P.Meet i j
  /-- there is a node -/
  neN : Nonempty P.N
  /-- there is an open rectangle -/
  neO : Nonempty P.O

theorem l_opn (o : P.O) : P.l (P.opn o) = P.p o := rfl
theorem r_opn (o : P.O) : P.r (P.opn o) = P.q o := rfl
theorem r_node (t : P.N) : P.r (P.node t) = P.rho t := rfl
theorem s_node (t : P.N) : P.s (P.node t) = P.tau t := rfl

/-! ## The step: positions

The sides and events of `P'` (Section 3.4) are triples of integers in `[0, L)`, ordered like words in a
dictionary, and every triple is written as one number (`pos`).

From left to right, for an open rectangle `o` and a node `t`:
* the side `x` of the base copy `B_o` is `(p_o, x, 1)`;
* the side `y` of the inserted copy `C_t` is `(p_o, ρ_t, 0)` for `y = p_o`, `(p_o, ρ_t, y - p_o + 1)` for the
  other `y` in the window `[p_o, q_o]`, and `(y, ρ_t, 0)` for `y` in no window.

So the sides `C_t p_o`, `B_o ρ_t`, and the rest of the window of `C_t` follow each other as in (3.1).
Between the windows, the sides of the inserted copies are ordered by `y` first and by `ρ_t` second. In the
paper these parts of the copies stand one after the other. The proof works for both orders.

From top to bottom:
* the event `x` of `B_o` is `(x, 0, p_o)`;
* the event `y` of `C_t` is `(τ_t, 1, y)`;
* the postponed end of the stub `C_t x_o` is `(M, ρ_t, p_o)`. -/

/-- larger than every number that occurs in a triple -/
def L : ℤ := P.M + 2
/-- the triple `(u, v, w)` as one number -/
def pos (u v w : ℤ) : ℤ := (u * P.L + v) * P.L + w

open Classical in
/-- the left end of the window that contains `y`, and `y` itself if there is none -/
def base (y : ℤ) : ℤ := if h : ∃ o, P.p o ≤ y ∧ y ≤ P.q o then P.p h.choose else y
/-- the third entry of the triple of `y` in an inserted copy; it is never 1, because 1 belongs to the sides of
the base copy -/
def off (y : ℤ) : ℤ := if P.base y = y then 0 else y - P.base y + 1

/-- the side `x` of the base copy `B_o` -/
def xB (o : P.O) (x : ℤ) : ℤ := P.pos (P.p o) x 1
/-- the side `y` of the inserted copy `C_t` -/
def xC (t : P.N) (y : ℤ) : ℤ := P.pos (P.base y) (P.rho t) (P.off y)
/-- the event `x` of the base copy `B_o` -/
def tB (o : P.O) (x : ℤ) : ℤ := P.pos x 0 (P.p o)
/-- the event `y` of the inserted copy `C_t` -/
def tC (t : P.N) (y : ℤ) : ℤ := P.pos (P.tau t) 1 y
/-- the postponed end of the open rectangle of `C_t` with the left side `a` -/
def tZ (t : P.N) (a : ℤ) : ℤ := P.pos P.M (P.rho t) a

open Classical in
/-- The plan `P'` (Section 3.4): a base copy `B_o` of `P` for every open rectangle `o` and an inserted copy
`C_t` for every node `t`. The nodes of `P'` are all copies of nodes, and its open rectangles are the stubs
`C_t x_o`, whose ends are postponed. -/
def step : Plan where
  I := (P.O ⊕ P.N) × P.I
  N := (P.O ⊕ P.N) × P.N
  O := P.N × P.O
  l := fun x => x.1.elim (fun o => P.xB o (P.l x.2)) (fun t => P.xC t (P.l x.2))
  r := fun x => x.1.elim (fun o => P.xB o (P.r x.2)) (fun t => P.xC t (P.r x.2))
  s := fun x => x.1.elim (fun o => P.tB o (P.s x.2)) (fun t => P.tC t (P.s x.2))
  e := fun x => x.1.elim (fun o => P.tB o (P.e x.2))
    (fun t => if ∃ o, P.opn o = x.2 then P.tZ t (P.l x.2) else P.tC t (P.e x.2))
  node := fun x => (x.1, P.node x.2)
  opn := fun x => (Sum.inr x.1, P.opn x.2)
  M := P.L ^ 3
  E := P.pos P.M 0 0 - 1

/-! ## The names in `P'` -/

/-- the rectangle `i` in the base copy `B_o` -/
def bI (o : P.O) (i : P.I) : P.step.I := (Sum.inl o, i)
/-- the rectangle `i` in the inserted copy `C_t` -/
def cI (t : P.N) (i : P.I) : P.step.I := (Sum.inr t, i)
/-- the node `u` in the base copy `B_o` -/
def bN (o : P.O) (u : P.N) : P.step.N := (Sum.inl o, u)
/-- the node `u` in the inserted copy `C_t` -/
def cN (t : P.N) (u : P.N) : P.step.N := (Sum.inr t, u)
/-- the stub `C_t x_o`, as an open rectangle of `P'` -/
def stub (t : P.N) (o : P.O) : P.step.O := (t, o)

/-- Every rectangle of `P'` lies in a base copy or in an inserted copy. -/
theorem forall_I {A : P.step.I → Prop} (h1 : ∀ o i, A (P.bI o i)) (h2 : ∀ t i, A (P.cI t i)) (x) : A x := by
  obtain ⟨k, i⟩ := x
  cases k with
  | inl o => exact h1 o i
  | inr t => exact h2 t i

/-- Every node of `P'` lies in a base copy or in an inserted copy. -/
theorem forall_N {A : P.step.N → Prop} (h1 : ∀ o u, A (P.bN o u)) (h2 : ∀ t u, A (P.cN t u)) (x) : A x := by
  obtain ⟨k, i⟩ := x
  cases k with
  | inl o => exact h1 o i
  | inr t => exact h2 t i

/-- Every open rectangle of `P'` is a stub. -/
theorem forall_O {A : P.step.O → Prop} (h : ∀ t o, A (P.stub t o)) (x) : A x := by
  obtain ⟨t, o⟩ := x
  exact h t o

variable {P} in
theorem bI_inj {o o' : P.O} {i i' : P.I} (h : P.bI o i = P.bI o' i') : o = o' ∧ i = i' :=
  ⟨Sum.inl.inj (congrArg Prod.fst h), congrArg Prod.snd h⟩

variable {P} in
theorem cI_inj {t t' : P.N} {i i' : P.I} (h : P.cI t i = P.cI t' i') : t = t' ∧ i = i' :=
  ⟨Sum.inr.inj (congrArg Prod.fst h), congrArg Prod.snd h⟩

variable {P} in
theorem bI_ne_cI {o : P.O} {t : P.N} {i i' : P.I} (h : P.bI o i = P.cI t i') : False :=
  Sum.inl_ne_inr (congrArg Prod.fst h)

theorem l_bI (o i) : P.step.l (P.bI o i) = P.xB o (P.l i) := rfl
theorem r_bI (o i) : P.step.r (P.bI o i) = P.xB o (P.r i) := rfl
theorem s_bI (o i) : P.step.s (P.bI o i) = P.tB o (P.s i) := rfl
theorem e_bI (o i) : P.step.e (P.bI o i) = P.tB o (P.e i) := rfl
theorem l_cI (t i) : P.step.l (P.cI t i) = P.xC t (P.l i) := rfl
theorem r_cI (t i) : P.step.r (P.cI t i) = P.xC t (P.r i) := rfl
theorem s_cI (t i) : P.step.s (P.cI t i) = P.tC t (P.s i) := rfl
/-- The end of a stub is postponed. -/
theorem e_stub (t o) : P.step.e (P.cI t (P.opn o)) = P.tZ t (P.p o) :=
  ite_eq_left (⟨o, rfl⟩ : ∃ o', P.opn o' = P.opn o)
/-- The other ends of an inserted copy are not postponed. -/
theorem e_cI (t i) (h : ∀ o, P.opn o ≠ i) : P.step.e (P.cI t i) = P.tC t (P.e i) :=
  ite_eq_right (fun ⟨o, ho⟩ => h o ho)
theorem node_bN (o u) : P.step.node (P.bN o u) = P.bI o (P.node u) := rfl
theorem node_cN (t u) : P.step.node (P.cN t u) = P.cI t (P.node u) := rfl
theorem opn_stub (t o) : P.step.opn (P.stub t o) = P.cI t (P.opn o) := rfl
theorem rho_bN (o u) : P.step.rho (P.bN o u) = P.xB o (P.rho u) := rfl
theorem rho_cN (t u) : P.step.rho (P.cN t u) = P.xC t (P.rho u) := rfl
theorem tau_bN (o u) : P.step.tau (P.bN o u) = P.tB o (P.tau u) := rfl
theorem tau_cN (t u) : P.step.tau (P.cN t u) = P.tC t (P.tau u) := rfl
theorem p_stub (t o) : P.step.p (P.stub t o) = P.xC t (P.p o) := rfl
theorem q_stub (t o) : P.step.q (P.stub t o) = P.xC t (P.q o) := rfl
theorem M_step : P.step.M = P.L ^ 3 := rfl
theorem E_step : P.step.E = P.pos P.M 0 0 - 1 := rfl

/-- `k' = (A + N) k`, see (3.2) -/
theorem card_step_I : Fintype.card P.step.I = (Fintype.card P.O + Fintype.card P.N) * Fintype.card P.I :=
  (Fintype.card_prod (P.O ⊕ P.N) P.I).trans (congrArg (· * Fintype.card P.I) Fintype.card_sum)
/-- `N' = (A + N) N`, see (3.2) -/
theorem card_step_N : Fintype.card P.step.N = (Fintype.card P.O + Fintype.card P.N) * Fintype.card P.N :=
  (Fintype.card_prod (P.O ⊕ P.N) P.N).trans (congrArg (· * Fintype.card P.N) Fintype.card_sum)
/-- `A' = A N`, see (3.2) -/
theorem card_step_O : Fintype.card P.step.O = Fintype.card P.N * Fintype.card P.O :=
  Fintype.card_prod P.N P.O

end Plan

/-- The first plan `P₀` (Section 3.3): the node is `[0, 2) × [0, 2)` and the open rectangle is
`[1, 3) × [1, 3)`. -/
def start : Plan where
  I := Bool
  N := Unit
  O := Unit
  l := fun i => if i then 1 else 0
  r := fun i => if i then 3 else 2
  s := fun i => if i then 1 else 0
  e := fun i => if i then 3 else 2
  node := fun _ => false
  opn := fun _ => true
  M := 4
  E := 2

/-- The plans `P₀, P₁, P₂, ...`, each one made from the one before by the step. -/
def plans : ℕ → Plan
  | 0 => start
  | m + 1 => (plans m).step

end RectangleCovers
