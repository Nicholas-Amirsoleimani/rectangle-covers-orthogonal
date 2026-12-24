module

public import RectangleCovers.Statement
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Linarith

/-! # Rectangles, and unions of rectangles

`θ` is a true minimum (`unionOf_theta`, `theta_le`), and a rectangle is connected (`box_connected`). -/

@[expose] public section

noncomputable section

namespace RectangleCovers

theorem mem_box {a b c d x y : ℤ} : (x, y) ∈ box a b c d ↔ (a ≤ x ∧ x < b) ∧ (c ≤ y ∧ y < d) := by
  show (x, y) ∈ Finset.Ico a b ×ˢ Finset.Ico c d ↔ _
  rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]

/-! ## Unions of rectangles -/

/-- A single cell of `R` is a rectangle in `R`. -/
theorem isRect_cell {R : Finset Cell} {p : Cell} (hp : p ∈ R) : IsRect R {p} := by
  obtain ⟨x, y⟩ := p
  refine ⟨x, x + 1, y, y + 1, by omega, by omega, ?_, ?_⟩
  · ext ⟨x', y'⟩
    rw [Finset.mem_singleton, mem_box, Prod.mk.injEq]
    omega
  · intro q hq
    rw [Finset.mem_singleton.1 hq]
    exact hp

/-- Every finite set of cells is a union of rectangles, for example of its cells. -/
theorem unionOf_card (R : Finset Cell) : UnionOf R.card R := by
  refine ⟨fun i => {(R.equivFin.symm i : Cell)}, fun i => isRect_cell (R.equivFin.symm i).2, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · refine ⟨R.equivFin ⟨p, hp⟩, ?_⟩
    show p ∈ ({(R.equivFin.symm (R.equivFin ⟨p, hp⟩) : Cell)} : Finset Cell)
    rw [Equiv.symm_apply_apply]
    exact Finset.mem_singleton_self p
  · rintro ⟨i, hi⟩
    rw [Finset.mem_singleton.1 hi]
    exact (R.equivFin.symm i).2

/-- `R` is a union of `θ(R)` rectangles. -/
theorem unionOf_theta (R : Finset Cell) : UnionOf (theta R) R :=
  Nat.sInf_mem (s := {k | UnionOf k R}) ⟨R.card, unionOf_card R⟩

/-- If `R` is a union of `k` rectangles, then `θ(R) ≤ k`. -/
theorem theta_le {R : Finset Cell} {k : ℕ} (h : UnionOf k R) : theta R ≤ k :=
  Nat.sInf_le (s := {k | UnionOf k R}) h

/-! ## Paths -/

/-- A path for a relation is also a path for every weaker relation. -/
theorem path_mono {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.tail (h _ _ h2)

/-- If `f z` and `f (z + 1)` are related in both directions whenever `z` and `z + 1` lie in `[a, b)`, then there
is a path from `f x` to `f y` for all `x` and `y` in `[a, b)`. -/
theorem path_int {r : Cell → Cell → Prop} (f : ℤ → Cell) {a b : ℤ}
    (h : ∀ z, a ≤ z → z + 1 < b → r (f z) (f (z + 1)) ∧ r (f (z + 1)) (f z)) {x y : ℤ} (h1 : a ≤ x) (h2 : x < b)
    (h3 : a ≤ y) (h4 : y < b) : Relation.ReflTransGen r (f x) (f y) := by
  have key : ∀ (n : ℕ) (x : ℤ), a ≤ x → x + n < b →
      Relation.ReflTransGen r (f x) (f (x + n)) ∧ Relation.ReflTransGen r (f (x + n)) (f x) := by
    intro n
    induction n with
    | zero =>
      intro x _ _
      have e : x + ((0 : ℕ) : ℤ) = x := by omega
      rw [e]
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ n ih =>
      intro x h5 h6
      have e : x + ((n + 1 : ℕ) : ℤ) = x + n + 1 := by omega
      rw [e]
      obtain ⟨p1, p2⟩ := ih x h5 (by omega)
      obtain ⟨s1, s2⟩ := h (x + n) (by omega) (by omega)
      exact ⟨p1.tail s1, (Relation.ReflTransGen.single s2).trans p2⟩
  rcases le_total x y with h5 | h5
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = x + n := ⟨(y - x).toNat, by omega⟩
    exact (key n x h1 h4).1
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = y + n := ⟨(x - y).toNat, by omega⟩
    exact (key n y h3 h2).2

/-- A rectangle is connected. -/
theorem box_connected (a b c d : ℤ) : Connected (box a b c d) := by
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
  obtain ⟨hx, hy⟩ := mem_box.1 hp
  obtain ⟨hx', hy'⟩ := mem_box.1 hq
  have h1 := path_int (r := fun u v => u ∈ box a b c d ∧ v ∈ box a b c d ∧ NextTo u v) (fun z => (z, y))
    (a := a) (b := b) (fun z z1 z2 =>
      have m1 : (z, y) ∈ box a b c d := mem_box.2 ⟨⟨z1, by omega⟩, hy⟩
      have m2 : (z + 1, y) ∈ box a b c d := mem_box.2 ⟨⟨by omega, z2⟩, hy⟩
      ⟨⟨m1, m2, Or.inl ⟨rfl, Or.inl rfl⟩⟩, ⟨m2, m1, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩) hx.1 hx.2 hx'.1 hx'.2
  have h2 := path_int (r := fun u v => u ∈ box a b c d ∧ v ∈ box a b c d ∧ NextTo u v) (fun z => (x', z))
    (a := c) (b := d) (fun z z1 z2 =>
      have m1 : (x', z) ∈ box a b c d := mem_box.2 ⟨hx', ⟨z1, by omega⟩⟩
      have m2 : (x', z + 1) ∈ box a b c d := mem_box.2 ⟨hx', ⟨by omega, z2⟩⟩
      ⟨⟨m1, m2, Or.inr ⟨rfl, Or.inl rfl⟩⟩, ⟨m2, m1, Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩) hy.1 hy.2 hy'.1 hy'.2
  exact h1.trans h2

end RectangleCovers
