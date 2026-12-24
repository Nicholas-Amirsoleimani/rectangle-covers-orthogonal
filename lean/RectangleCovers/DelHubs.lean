module

public import RectangleCovers.DelStep
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Hubs and leaves (Section 6.6)

A hub is a left or a right side of `P`. A leaf is another side together with a private cell, whose run begins at
the hub and ends at the leaf, or begins at the leaf and ends at the hub. The hubs with at least two leaves give
the nodes. For a hub that is a left side we take the leaf with the smallest state, and for a hub that is a right
side the leaf with the largest state. This is the node leaf.

There are three small differences from the paper. A hub without leaves is not forbidden. That there are twice as
many leaves as hubs is one of the conditions (`two`). And no run of a leaf begins with the left side of a late
rectangle or ends with the right side of an early one (`lo_ne`, `hi_ne`); this is why the first plan is not the
one of the paper. -/

@[expose] public section

noncomputable section

namespace RectangleCovers.TPlan

/-- The hubs and leaves of a plan. -/
structure Hubs (P : TPlan) where
  /-- the names of the hubs -/
  U : Type
  /-- the names of the leaves -/
  V : Type
  [fU : Fintype U]
  [fV : Fintype V]
  /-- the hub to which the leaf belongs -/
  hub : V → U
  /-- Is the hub a left side? (Otherwise it is a right side.) -/
  left : U → Bool
  /-- the hub, as a side of the plan -/
  su : U → ℤ
  /-- the leaf, as a side of the plan -/
  sv : V → ℤ
  /-- the column of the private cell that is chosen for the leaf -/
  x : V → ℤ
  /-- the state of this cell -/
  tau : V → ℤ
  /-- the hub that is the left side of the early rectangle `o` -/
  pm : P.O → U
  /-- the hub that is the right side of the late rectangle `o` -/
  qp : P.O → U

attribute [instance] Hubs.fU Hubs.fV

variable {P : TPlan}

namespace Hubs
variable (h : P.Hubs)

/-- the left end of the run between the leaf `v` and its hub -/
def lo (v : h.V) : ℤ := bif h.left (h.hub v) then h.su (h.hub v) else h.sv v
/-- the right end of this run -/
def hi (v : h.V) : ℤ := bif h.left (h.hub v) then h.sv v else h.su (h.hub v)

open Classical in
/-- the number of leaves of the hub `u` -/
def deg (u : h.U) : ℕ := (Finset.univ.filter fun v => h.hub v = u).card

/-- the hubs with at least two leaves -/
abbrev HN : Type := {u : h.U // 2 ≤ h.deg u}

variable {h}
theorem lo_left {v : h.V} (e : h.left (h.hub v) = true) : h.lo v = h.su (h.hub v) := by unfold lo; rw [e]; rfl
theorem hi_left {v : h.V} (e : h.left (h.hub v) = true) : h.hi v = h.sv v := by unfold hi; rw [e]; rfl
theorem lo_right {v : h.V} (e : h.left (h.hub v) = false) : h.lo v = h.sv v := by unfold lo; rw [e]; rfl
theorem hi_right {v : h.V} (e : h.left (h.hub v) = false) : h.hi v = h.su (h.hub v) := by unfold hi; rw [e]; rfl

end Hubs

/-- The conditions on hubs and leaves. -/
structure HubsGood (h : P.Hubs) : Prop where
  /-- different hubs are different sides -/
  su_inj : ∀ u u', h.su u = h.su u' → u = u'
  /-- (S1): different leaves are different sides, so no side is a leaf of two hubs -/
  sv_inj : ∀ v v', h.sv v = h.sv v' → v = v'
  /-- (S1): no hub is a leaf -/
  suv : ∀ u v, h.su u ≠ h.sv v
  /-- the hubs lie strictly between `-M` and `M`, like all sides -/
  su_mem : ∀ u, -P.M < h.su u ∧ h.su u < P.M
  /-- (S2): the chosen cell is private, and its run is the one between the leaf and its hub -/
  priv : ∀ v, Priv P.region (h.x v) (h.tau v) (h.lo v) (h.hi v)
  /-- no such run begins with the left side of a late rectangle -/
  lo_ne : ∀ v o, h.lo v ≠ P.pL o
  /-- no such run ends with the right side of an early rectangle -/
  hi_ne : ∀ v o, h.hi v ≠ P.qE o
  /-- (S3): the left sides of the early rectangles are hubs; `pm o` is a left side -/
  pm_left : ∀ o, h.left (h.pm o) = true
  /-- (S3): it is the left side of `o` -/
  pm_su : ∀ o, h.su (h.pm o) = P.pE o
  /-- (S3): the right sides of the late rectangles are hubs; `qp o` is a right side -/
  qp_left : ∀ o, h.left (h.qp o) = false
  /-- (S3): it is the right side of `o` -/
  qp_su : ∀ o, h.su (h.qp o) = P.qL o
  /-- there are twice as many leaves as hubs -/
  two : Fintype.card h.V = 2 * Fintype.card h.U

namespace HubsGood
variable {h : P.Hubs}

theorem sv_mem (hP : P.Good) (g : HubsGood h) (v : h.V) : -P.M < h.sv v ∧ h.sv v < P.M := by
  have h1 := run_mem hP (g.priv v).run
  cases e : h.left (h.hub v) with
  | true => rw [Hubs.hi_left e] at h1; exact h1.2
  | false => rw [Hubs.lo_right e] at h1; exact h1.1

/-- Leaves whose runs have the same left end have the same hub. If this hub is a right side, they are the same
leaf. -/
theorem lo_eq (g : HubsGood h) {v v' : h.V} (e : h.lo v = h.lo v') :
    h.hub v = h.hub v' ∧ (h.left (h.hub v) = false → v = v') := by
  cases e1 : h.left (h.hub v) with
  | true =>
    cases e2 : h.left (h.hub v') with
    | true =>
      rw [Hubs.lo_left e1, Hubs.lo_left e2] at e
      exact ⟨g.su_inj _ _ e, fun h1 => absurd h1 (by decide)⟩
    | false =>
      rw [Hubs.lo_left e1, Hubs.lo_right e2] at e
      exact absurd e (g.suv _ _)
  | false =>
    cases e2 : h.left (h.hub v') with
    | true =>
      rw [Hubs.lo_right e1, Hubs.lo_left e2] at e
      exact absurd e.symm (g.suv _ _)
    | false =>
      rw [Hubs.lo_right e1, Hubs.lo_right e2] at e
      have e3 := g.sv_inj _ _ e
      exact ⟨congrArg h.hub e3, fun _ => e3⟩

/-- Leaves whose runs have the same right end have the same hub. If this hub is a left side, they are the same
leaf. -/
theorem hi_eq (g : HubsGood h) {v v' : h.V} (e : h.hi v = h.hi v') :
    h.hub v = h.hub v' ∧ (h.left (h.hub v) = true → v = v') := by
  cases e1 : h.left (h.hub v) with
  | true =>
    cases e2 : h.left (h.hub v') with
    | true =>
      rw [Hubs.hi_left e1, Hubs.hi_left e2] at e
      have e3 := g.sv_inj _ _ e
      exact ⟨congrArg h.hub e3, fun _ => e3⟩
    | false =>
      rw [Hubs.hi_left e1, Hubs.hi_right e2] at e
      exact absurd e.symm (g.suv _ _)
  | false =>
    cases e2 : h.left (h.hub v') with
    | true =>
      rw [Hubs.hi_right e1, Hubs.hi_left e2] at e
      exact absurd e (g.suv _ _)
    | false =>
      rw [Hubs.hi_right e1, Hubs.hi_right e2] at e
      exact ⟨g.su_inj _ _ e, fun h1 => absurd h1 (by decide)⟩

/-- Two different leaves of the same hub have different states. -/
theorem tau_ne (g : HubsGood h) {v v' : h.V} (e : h.hub v = h.hub v') (hn : v ≠ v') : h.tau v ≠ h.tau v' := by
  intro e0
  have r := (g.priv v).run
  have r' := (g.priv v').run
  rw [e0] at r
  have l1 := r.lt
  have l2 := r'.lt
  cases e1 : h.left (h.hub v) with
  | true =>
    have e2 : h.left (h.hub v') = true := by rw [← e]; exact e1
    have e3 : h.lo v = h.lo v' := by rw [Hubs.lo_left e1, Hubs.lo_left e2, e]
    have e4 := (r.unique (x := h.lo v) le_rfl l1 r' (by omega) (by omega)).2
    exact hn ((g.hi_eq e4).2 e1)
  | false =>
    have e2 : h.left (h.hub v') = false := by rw [← e]; exact e1
    have e3 : h.hi v = h.hi v' := by rw [Hubs.hi_right e1, Hubs.hi_right e2, e]
    have e4 := (r.unique (x := h.hi v - 1) (by omega) (by omega) r' (by omega) (by omega)).1
    exact hn ((g.lo_eq e4).2 e1)

/-- A hub with at least two leaves has a node leaf: the leaf with the smallest state if the hub is a left side,
and the leaf with the largest state if it is a right side. -/
theorem exists_nl (g : HubsGood h) (t : h.HN) : ∃ v, h.hub v = t.1 ∧ ∀ v', h.hub v' = t.1 → v' ≠ v →
    (h.left t.1 = true → h.tau v < h.tau v') ∧ (h.left t.1 = false → h.tau v' < h.tau v) := by
  classical
  have h0 : (Finset.univ.filter fun v => h.hub v = t.1).Nonempty := by
    refine Finset.card_pos.1 ?_
    have h1 : 2 ≤ h.deg t.1 := t.2
    have h2 : h.deg t.1 = (Finset.univ.filter fun v => h.hub v = t.1).card := by unfold Hubs.deg; congr
    omega
  cases e : h.left t.1 with
  | true =>
    obtain ⟨v, hv, hm⟩ := Finset.exists_min_image _ h.tau h0
    have hv' := (Finset.mem_filter.1 hv).2
    refine ⟨v, hv', fun v' h1 h2 => ⟨fun _ => ?_, fun h3 => absurd h3 (by decide)⟩⟩
    have h4 := hm v' (Finset.mem_filter.2 ⟨Finset.mem_univ v', h1⟩)
    have h5 := g.tau_ne (h1.trans hv'.symm) h2
    omega
  | false =>
    obtain ⟨v, hv, hm⟩ := Finset.exists_max_image _ h.tau h0
    have hv' := (Finset.mem_filter.1 hv).2
    refine ⟨v, hv', fun v' h1 h2 => ⟨fun h3 => absurd h3 (by decide), fun _ => ?_⟩⟩
    have h4 := hm v' (Finset.mem_filter.2 ⟨Finset.mem_univ v', h1⟩)
    have h5 := g.tau_ne (h1.trans hv'.symm) h2
    omega

/-- the node leaf -/
def nl (g : HubsGood h) (t : h.HN) : h.V := (g.exists_nl t).choose
theorem nl_hub (g : HubsGood h) (t : h.HN) : h.hub (g.nl t) = t.1 := (g.exists_nl t).choose_spec.1
theorem nl_tau (g : HubsGood h) (t : h.HN) {v : h.V} (h1 : h.hub v = t.1) (h2 : v ≠ g.nl t) :
    (h.left t.1 = true → h.tau (g.nl t) < h.tau v) ∧ (h.left t.1 = false → h.tau v < h.tau (g.nl t)) :=
  (g.exists_nl t).choose_spec.2 v h1 h2
/-- Different hubs have different node leaves. -/
theorem nl_inj (g : HubsGood h) {t t' : h.HN} (e : g.nl t = g.nl t') : t = t' :=
  Subtype.ext (by rw [← g.nl_hub t, ← g.nl_hub t', e])

/-- **The choice of the nodes.** There is one node for every hub with at least two leaves. It is the run between
the hub and its node leaf, with the private cell of this leaf. -/
@[reducible] def nodes (g : HubsGood h) : Nodes where
  N := h.HN
  c := fun t => h.lo (g.nl t)
  rho := fun t => h.hi (g.nl t)
  u := fun t => h.x (g.nl t)
  tau := fun t => h.tau (g.nl t)

/-- the number of all leaves -/
theorem sum_deg (h : P.Hubs) : ∑ u, h.deg u = Fintype.card h.V := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise (f := h.hub) (s := Finset.univ) (t := Finset.univ)
    (fun v _ => Finset.mem_coe.2 (Finset.mem_univ (h.hub v)))
  have h2 : (Finset.univ : Finset h.V).card = Fintype.card h.V := rfl
  rw [← h2, h1]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold Hubs.deg
  congr

/-- These are nodes, as in Definition 6.5. -/
theorem nodesGood (hP : P.Good) (g : HubsGood h) : P.NodesGood g.nodes where
  c_inj := fun t t' e => Subtype.ext (by
    have h1 := (g.lo_eq (v := g.nl t) (v' := g.nl t') e).1
    rw [g.nl_hub t, g.nl_hub t'] at h1
    exact h1)
  rho_inj := fun t t' e => Subtype.ext (by
    have h1 := (g.hi_eq (v := g.nl t) (v' := g.nl t') e).1
    rw [g.nl_hub t, g.nl_hub t'] at h1
    exact h1)
  priv := fun t => g.priv (g.nl t)
  neN := by
    by_contra hne
    have h1 : ∀ u, h.deg u ≤ 1 := by
      intro u
      by_contra h2
      exact hne ⟨⟨u, by omega⟩⟩
    have h2 : ∑ u, h.deg u ≤ ∑ _u : h.U, 1 := Finset.sum_le_sum fun u _ => h1 u
    have h3 : ∑ _u : h.U, 1 = Fintype.card h.U := by
      exact (Finset.card_eq_sum_ones _).symm
    obtain ⟨o⟩ := hP.neO
    have h4 : 0 < Fintype.card h.U := Fintype.card_pos_iff.2 ⟨h.pm o⟩
    have h5 := g.two
    rw [sum_deg, h3] at h2
    omega

/-- The state of a leaf that is not a node leaf satisfies the condition in the last sentence of Proposition 6.6. -/
theorem seen (g : HubsGood h) {v : h.V} (hv : ∀ t, g.nl t ≠ v) (t : h.HN) :
    (h.lo v = g.nodes.c t → g.nodes.tau t < h.tau v) ∧ (h.hi v = g.nodes.rho t → h.tau v < g.nodes.tau t) := by
  constructor
  · intro e
    obtain ⟨h1, h2⟩ := g.lo_eq (v := v) (v' := g.nl t) e
    have h3 : h.hub v = t.1 := h1.trans (g.nl_hub t)
    cases e1 : h.left (h.hub v) with
    | true => exact (g.nl_tau t h3 fun e2 => hv t e2.symm).1 (by rw [← h3]; exact e1)
    | false => exact absurd (h2 e1).symm (hv t)
  · intro e
    obtain ⟨h1, h2⟩ := g.hi_eq (v := v) (v' := g.nl t) e
    have h3 : h.hub v = t.1 := h1.trans (g.nl_hub t)
    cases e1 : h.left (h.hub v) with
    | true => exact absurd (h2 e1).symm (hv t)
    | false => exact (g.nl_tau t h3 fun e2 => hv t e2.symm).2 (by rw [← h3]; exact e1)

/-! ## The hubs and leaves of `P'` (Lemma 6.11) -/

open Classical in
/-- The hub of the copy `(k, v)` of the leaf `v`. In general it is the copy of the hub of `v` in the same copy `k`
of `P`. The only exceptions are the node leaves in the base copies: in `B_(i,j)`, the node leaf of `t` belongs to
the side `pE i` of `D_(t,j)` if its hub is a left side, and to the side `qL j` of `C_(t,i)` if its hub is a right
side. -/
def hub' (g : HubsGood h) : P.Copy g.nodes × h.V → P.Copy g.nodes × h.U
  | (Sum.inl (i, j), v) =>
    if e : ∃ t, g.nl t = v then
      (bif h.left (h.hub v) then (Sum.inr (Sum.inr (e.choose, j)), h.pm i) else (Sum.inr (Sum.inl (e.choose, i)), h.qp j))
    else (Sum.inl (i, j), h.hub v)
  | (Sum.inr κ, v) => (Sum.inr κ, h.hub v)

open Classical in
/-- The state of the private cell that is chosen for the copy `(k, v)` of the leaf `v`. The column of this cell is
`φ_K(x)` for `K = k`, where `x` is the column for `v`. -/
def tau' (g : HubsGood h) : P.Copy g.nodes × h.V → ℤ
  | (Sum.inl (i, j), v) =>
    if e : ∃ t, g.nl t = v then
      (bif h.left (h.hub v) then P.beta g.nodes (Sum.inl (e.choose, i))
        else P.beta g.nodes (Sum.inr (e.choose, j)) + P.T - 1)
    else (h.tau v + 1) * P.W g.nodes
  | (Sum.inr κ, v) => P.beta g.nodes κ + h.tau v

/-- **The hub system of `P'`.** The hubs are all copies of hubs, and the leaves are all copies of leaves. -/
def next (g : HubsGood h) : (P.step g.nodes).Hubs where
  U := P.Copy g.nodes × h.U
  V := P.Copy g.nodes × h.V
  hub := g.hub'
  left := fun y => h.left y.2
  su := fun y => P.xK g.nodes y.1 (h.su y.2)
  sv := fun y => P.xK g.nodes y.1 (h.sv y.2)
  x := fun y => P.phi g.nodes y.1 (h.x y.2)
  tau := g.tau'
  pm := fun o => (Sum.inr o.1, h.pm o.2)
  qp := fun o => (Sum.inr o.1, h.qp o.2)

/-- a leaf that is not a node leaf, in a base copy -/
theorem hub'_plain (g : HubsGood h) {v : h.V} (hv : ∀ t, g.nl t ≠ v) (i j : P.O) :
    g.hub' (Sum.inl (i, j), v) = (Sum.inl (i, j), h.hub v) := dite_eq_right fun ⟨t, e⟩ => hv t e
theorem tau'_plain (g : HubsGood h) {v : h.V} (hv : ∀ t, g.nl t ≠ v) (i j : P.O) :
    g.tau' (Sum.inl (i, j), v) = (h.tau v + 1) * P.W g.nodes := dite_eq_right fun ⟨t, e⟩ => hv t e

theorem node_of (g : HubsGood h) (t : h.HN) (e : ∃ t', g.nl t' = g.nl t) : e.choose = t := g.nl_inj e.choose_spec

/-- a node leaf whose hub is a left side, in a base copy -/
theorem hub'_left (g : HubsGood h) (t : h.HN) (hl : h.left t.1 = true) (i j : P.O) :
    g.hub' (Sum.inl (i, j), g.nl t) = (Sum.inr (Sum.inr (t, j)), h.pm i) := by
  have e : ∃ t', g.nl t' = g.nl t := ⟨t, rfl⟩
  refine (dite_eq_left e).trans ?_
  rw [g.node_of t e, g.nl_hub t, hl]
  rfl
theorem tau'_left (g : HubsGood h) (t : h.HN) (hl : h.left t.1 = true) (i j : P.O) :
    g.tau' (Sum.inl (i, j), g.nl t) = P.beta g.nodes (Sum.inl (t, i)) := by
  have e : ∃ t', g.nl t' = g.nl t := ⟨t, rfl⟩
  refine (dite_eq_left e).trans ?_
  rw [g.node_of t e, g.nl_hub t, hl]
  rfl
/-- a node leaf whose hub is a right side, in a base copy -/
theorem hub'_right (g : HubsGood h) (t : h.HN) (hl : h.left t.1 = false) (i j : P.O) :
    g.hub' (Sum.inl (i, j), g.nl t) = (Sum.inr (Sum.inl (t, i)), h.qp j) := by
  have e : ∃ t', g.nl t' = g.nl t := ⟨t, rfl⟩
  refine (dite_eq_left e).trans ?_
  rw [g.node_of t e, g.nl_hub t, hl]
  rfl
theorem tau'_right (g : HubsGood h) (t : h.HN) (hl : h.left t.1 = false) (i j : P.O) :
    g.tau' (Sum.inl (i, j), g.nl t) = P.beta g.nodes (Sum.inr (t, j)) + P.T - 1 := by
  have e : ∃ t', g.nl t' = g.nl t := ⟨t, rfl⟩
  refine (dite_eq_left e).trans ?_
  rw [g.node_of t e, g.nl_hub t, hl]
  rfl

/-- If the copy of a leaf keeps its hub, then its run is the copy of the run of this leaf. -/
theorem next_keep (g : HubsGood h) (k : P.Copy g.nodes) (v : h.V) (e : g.hub' (k, v) = (k, h.hub v)) :
    g.next.lo (k, v) = P.xK g.nodes k (h.lo v) ∧ g.next.hi (k, v) = P.xK g.nodes k (h.hi v) := by
  have e1 : g.next.hub (k, v) = ((k, h.hub v) : P.Copy g.nodes × h.U) := e
  have e2 : g.next.left (g.next.hub (k, v)) = h.left (h.hub v) := by rw [e1]; rfl
  have e3 : g.next.su (g.next.hub (k, v)) = P.xK g.nodes k (h.su (h.hub v)) := by rw [e1]; rfl
  have e4 : g.next.sv (k, v) = P.xK g.nodes k (h.sv v) := rfl
  cases e5 : h.left (h.hub v) with
  | true =>
    rw [e5] at e2
    rw [Hubs.lo_left e2, Hubs.hi_left e2, Hubs.lo_left e5, Hubs.hi_left e5, e3, e4]
    exact ⟨rfl, rfl⟩
  | false =>
    rw [e5] at e2
    rw [Hubs.lo_right e2, Hubs.hi_right e2, Hubs.lo_right e5, Hubs.hi_right e5, e3, e4]
    exact ⟨rfl, rfl⟩

theorem pE_ne_pL (hP : P.Good) (i o : P.O) : P.pE i ≠ P.pL o := by
  have h1 := hP.wel i o
  have h2 := hP.pqE i
  have h3 := hP.pqL o
  omega
theorem qL_ne_qE (hP : P.Good) (j o : P.O) : P.qL j ≠ P.qE o := by
  have h1 := hP.wel o j
  have h2 := hP.pqE o
  have h3 := hP.pqL j
  omega

/-- **Every leaf of `P'` has the private cell that (S2) asks for**, and the ends of its run satisfy `lo_ne` and
`hi_ne`. -/
theorem next_leaf (hP : P.Good) (g : HubsGood h) (y : g.next.V) :
    Priv (P.step g.nodes).region (g.next.x y) (g.next.tau y) (g.next.lo y) (g.next.hi y) ∧
      (∀ o, g.next.lo y ≠ (P.step g.nodes).pL o) ∧ ∀ o, g.next.hi y ≠ (P.step g.nodes).qE o := by
  have hS := g.nodesGood hP
  obtain ⟨k, v⟩ : P.Copy g.nodes × h.V := y
  have hv := g.priv v
  obtain ⟨la, lb⟩ := run_mem hP hv.run
  -- the last two claims, for a leaf that keeps its hub
  have keep : ∀ (e : g.hub' (k, v) = (k, h.hub v)),
      (∀ o, g.next.lo (k, v) ≠ (P.step g.nodes).pL o) ∧ ∀ o, g.next.hi (k, v) ≠ (P.step g.nodes).qE o := by
    intro e
    obtain ⟨e1, e2⟩ := g.next_keep k v e
    constructor
    · rintro ⟨κ, o⟩ h1
      rw [e1, pL_step] at h1
      exact g.lo_ne v o (xK_inj hP hS la (hP.pL_mem o) h1).2
    · rintro ⟨κ, o⟩ h1
      rw [e2, qE_step] at h1
      exact g.hi_ne v o (xK_inj hP hS lb (hP.qE_mem o) h1).2
  rcases k with ⟨i, j⟩ | ⟨t, i⟩ | ⟨t, j⟩
  · by_cases hn : ∃ t, g.nl t = v
    · obtain ⟨t, rfl⟩ := hn
      cases hl : h.left t.1 with
      | true =>
        have hl' : h.left (h.hub (g.nl t)) = true := by rw [g.nl_hub t]; exact hl
        have e1 : g.next.hub (Sum.inl (i, j), g.nl t) = ((Sum.inr (Sum.inr (t, j)), h.pm i) : P.Copy g.nodes × h.U) :=
          g.hub'_left t hl i j
        have e2 : g.next.left (g.next.hub (Sum.inl (i, j), g.nl t)) = true := by rw [e1]; exact g.pm_left i
        have e3 : g.next.lo (Sum.inl (i, j), g.nl t) = P.xK g.nodes (Sum.inr (Sum.inr (t, j))) (P.pE i) := by
          rw [Hubs.lo_left e2, e1, ← g.pm_su i]; rfl
        have e4 : g.next.hi (Sum.inl (i, j), g.nl t) = P.xK g.nodes (Sum.inl (i, j)) (g.nodes.rho t) := by
          rw [Hubs.hi_left e2]
          show P.xK g.nodes (Sum.inl (i, j)) (h.sv (g.nl t)) = P.xK g.nodes (Sum.inl (i, j)) (h.hi (g.nl t))
          rw [Hubs.hi_left hl']
        have e5 : g.next.tau (Sum.inl (i, j), g.nl t) = P.beta g.nodes (Sum.inl (t, i)) := g.tau'_left t hl i j
        rw [e3, e4, e5]
        refine ⟨priv_left hP hS t i j, ?_, ?_⟩
        · rintro ⟨κ, o⟩ h1
          rw [pL_step] at h1
          exact pE_ne_pL hP i o (xK_inj hP hS (hP.pE_mem i) (hP.pL_mem o) h1).2
        · rintro ⟨κ, o⟩ h1
          rw [qE_step] at h1
          exact absurd (xK_inj hP hS lb (hP.qE_mem o) h1).1 Sum.inl_ne_inr
      | false =>
        have hl' : h.left (h.hub (g.nl t)) = false := by rw [g.nl_hub t]; exact hl
        have e1 : g.next.hub (Sum.inl (i, j), g.nl t) = ((Sum.inr (Sum.inl (t, i)), h.qp j) : P.Copy g.nodes × h.U) :=
          g.hub'_right t hl i j
        have e2 : g.next.left (g.next.hub (Sum.inl (i, j), g.nl t)) = false := by rw [e1]; exact g.qp_left j
        have e3 : g.next.hi (Sum.inl (i, j), g.nl t) = P.xK g.nodes (Sum.inr (Sum.inl (t, i))) (P.qL j) := by
          rw [Hubs.hi_right e2, e1, ← g.qp_su j]; rfl
        have e4 : g.next.lo (Sum.inl (i, j), g.nl t) = P.xK g.nodes (Sum.inl (i, j)) (g.nodes.c t) := by
          rw [Hubs.lo_right e2]
          show P.xK g.nodes (Sum.inl (i, j)) (h.sv (g.nl t)) = P.xK g.nodes (Sum.inl (i, j)) (h.lo (g.nl t))
          rw [Hubs.lo_right hl']
        have e5 : g.next.tau (Sum.inl (i, j), g.nl t) = P.beta g.nodes (Sum.inr (t, j)) + P.T - 1 := g.tau'_right t hl i j
        rw [e3, e4, e5]
        refine ⟨priv_right hP hS t i j, ?_, ?_⟩
        · rintro ⟨κ, o⟩ h1
          rw [pL_step] at h1
          exact absurd (xK_inj hP hS la (hP.pL_mem o) h1).1 Sum.inl_ne_inr
        · rintro ⟨κ, o⟩ h1
          rw [qE_step] at h1
          exact qL_ne_qE hP j o (xK_inj hP hS (hP.qL_mem j) (hP.qE_mem o) h1).2
    · have hn' : ∀ t, g.nl t ≠ v := fun t e => hn ⟨t, e⟩
      have e := g.hub'_plain hn' i j
      refine ⟨?_, keep e⟩
      obtain ⟨e1, e2⟩ := g.next_keep _ v e
      have e3 : g.next.tau (Sum.inl (i, j), v) = (h.tau v + 1) * P.W g.nodes := g.tau'_plain hn' i j
      rw [e1, e2, e3]
      exact priv_base hP hS i j hv (fun t => (g.seen hn' t).1) (fun t => (g.seen hn' t).2)
  · refine ⟨?_, keep rfl⟩
    obtain ⟨e1, e2⟩ := g.next_keep (Sum.inr (Sum.inl (t, i))) v rfl
    rw [e1, e2]
    exact priv_C hP hS t i hv (g.lo_ne v)
  · refine ⟨?_, keep rfl⟩
    obtain ⟨e1, e2⟩ := g.next_keep (Sum.inr (Sum.inr (t, j))) v rfl
    rw [e1, e2]
    exact priv_D hP hS t j hv (g.hi_ne v)

/-- **Lemma 6.11.** These hubs and leaves of `P'` satisfy all conditions. -/
theorem next_good (hP : P.Good) (g : HubsGood h) : HubsGood g.next where
  su_inj := by
    rintro ⟨k, u⟩ ⟨k', u'⟩ e
    obtain ⟨e1, e2⟩ := xK_inj hP (g.nodesGood hP) (g.su_mem u) (g.su_mem u') e
    exact Prod.ext e1 (g.su_inj u u' e2)
  sv_inj := by
    rintro ⟨k, v⟩ ⟨k', v'⟩ e
    obtain ⟨e1, e2⟩ := xK_inj hP (g.nodesGood hP) (g.sv_mem hP v) (g.sv_mem hP v') e
    exact Prod.ext e1 (g.sv_inj v v' e2)
  suv := by
    rintro ⟨k, u⟩ ⟨k', v⟩ e
    exact g.suv u v (xK_inj hP (g.nodesGood hP) (g.su_mem u) (g.sv_mem hP v) e).2
  su_mem := fun y => xK_mem hP (g.nodesGood hP) y.1 (lx (g.su_mem y.2))
  priv := fun y => (g.next_leaf hP y).1
  lo_ne := fun y => (g.next_leaf hP y).2.1
  hi_ne := fun y => (g.next_leaf hP y).2.2
  pm_left := fun o => g.pm_left o.2
  pm_su := fun o => congrArg (P.xK g.nodes (Sum.inr o.1)) (g.pm_su o.2)
  qp_left := fun o => g.qp_left o.2
  qp_su := fun o => congrArg (P.xK g.nodes (Sum.inr o.1)) (g.qp_su o.2)
  two := by
    show Fintype.card (P.Copy g.nodes × h.V) = 2 * Fintype.card (P.Copy g.nodes × h.U)
    rw [Fintype.card_prod, Fintype.card_prod, g.two]
    ring

end HubsGood
end RectangleCovers.TPlan
