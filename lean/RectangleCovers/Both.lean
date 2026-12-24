module

public import RectangleCovers.BothStatement
public import RectangleCovers.Main

/-! # Both directions (Theorem 5.1)

As in Section 5, a region `R` is joined with a copy of itself in which rows and columns are exchanged, by a
rectangle `J` between them: `Q = R ∪ J ∪ Rᵀ`. In the paper `R` lies in the square `[0, n) × [0, n)`. Here
`[a, b) × [c, d)` is the smallest box that contains `R`, so nothing has to be known about the place of the
regions `P_m`. Then `J = [a, b) × [d, d + 1 + (b - a))`, and `Rᵀ` lies to the right of `J`, in the rows of `J`
without the first one. -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-! ## Rows and columns exchanged -/

theorem mem_transpose {R : Finset Cell} {x y : ℤ} : (x, y) ∈ transpose R ↔ (y, x) ∈ R := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hp, e⟩ := Finset.mem_image.1 h
    have e1 : b = x := congrArg Prod.fst e
    have e2 : a = y := congrArg Prod.snd e
    rw [← e1, ← e2]
    exact hp
  · intro h
    exact Finset.mem_image.2 ⟨(y, x), h, rfl⟩

/-- `R` with rows and columns exchanged, then moved by `u` columns to the right and `v` rows down -/
def turn (u v : ℤ) (R : Finset Cell) : Finset Cell := R.image fun p => (p.2 + u, p.1 + v)

theorem mem_turn {R : Finset Cell} {u v x y : ℤ} : (x, y) ∈ turn u v R ↔ (y - v, x - u) ∈ R := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hp, e⟩ := Finset.mem_image.1 h
    have e1 : b + u = x := congrArg Prod.fst e
    have e2 : a + v = y := congrArg Prod.snd e
    have e3 : y - v = a := by omega
    have e4 : x - u = b := by omega
    rw [e3, e4]
    exact hp
  · intro h
    exact Finset.mem_image.2 ⟨(y - v, x - u), h, Prod.ext (sub_add_cancel x u) (sub_add_cancel y v)⟩

theorem turn_box (u v a b c d : ℤ) : turn u v (box a b c d) = box (c + u) (d + u) (a + v) (b + v) := by
  ext ⟨x, y⟩
  rw [mem_turn, mem_box, mem_box]
  omega

theorem isRect_turn {R Q : Finset Cell} (h : IsRect R Q) (u v : ℤ) : IsRect (turn u v R) (turn u v Q) := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := h
  refine ⟨c + u, d + u, a + v, b + v, by omega, by omega, ?_, Finset.image_subset_image h4⟩
  rw [h3]
  exact turn_box u v a b c d

theorem nextTo_symm {p q : Cell} (h : NextTo p q) : NextTo q p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

theorem nextTo_turn {p q : Cell} (h : NextTo p q) (u v : ℤ) : NextTo (p.2 + u, p.1 + v) (q.2 + u, q.1 + v) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  have h' : (y = y' ∧ (x' = x + 1 ∨ x = x' + 1)) ∨ (x = x' ∧ (y' = y + 1 ∨ y = y' + 1)) := h
  show (x + v = x' + v ∧ (y' + u = y + u + 1 ∨ y + u = y' + u + 1)) ∨
    (y + u = y' + u ∧ (x' + v = x + v + 1 ∨ x + v = x' + v + 1))
  omega

/-- A map that respects the relations takes paths to paths. -/
theorem path_lift {α β : Type} {r : α → α → Prop} {p : β → β → Prop} (f : α → β) (h : ∀ a b, r a b → p (f a) (f b))
    {a b : α} (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.tail (h _ _ h2)

theorem connected_turn {R : Finset Cell} (h : Connected R) (u v : ℤ) : Connected (turn u v R) := by
  intro p hp q hq
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
  exact path_lift (fun p : Cell => ((p.2 + u, p.1 + v) : Cell)) (fun a b hab =>
    ⟨Finset.mem_image_of_mem _ hab.1, Finset.mem_image_of_mem _ hab.2.1, nextTo_turn hab.2.2 u v⟩) (h p' hp' q' hq')

theorem noCornerContact_turn {R : Finset Cell} (h : NoCornerContact R) (u v : ℤ) : NoCornerContact (turn u v R) := by
  intro x y
  obtain ⟨h1, h2⟩ := h (y - v) (x - u)
  have e1 : x + 1 - u = x - u + 1 := by omega
  have e2 : y + 1 - v = y - v + 1 := by omega
  rw [mem_turn, mem_turn, mem_turn, mem_turn, e1, e2]
  exact ⟨fun ⟨a, b, c, d⟩ => h1 ⟨a, b, d, c⟩, fun ⟨a, b, c, d⟩ => h2 ⟨b, a, c, d⟩⟩

/-! ## Unions of rectangles, unions of connected sets -/

/-- A union of rectangles that are numbered by a finite type `ι` is a union of `|ι|` rectangles. -/
theorem unionOf_fintype {ι : Type} [Fintype ι] {R : Finset Cell} (Q : ι → Finset Cell) (h1 : ∀ i, IsRect R (Q i))
    (h2 : ∀ p, p ∈ R ↔ ∃ i, p ∈ Q i) : UnionOf (Fintype.card ι) R := by
  refine ⟨fun k => Q ((Fintype.equivFin ι).symm k), fun k => h1 _, fun p => (h2 p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    refine ⟨Fintype.equivFin ι i, ?_⟩
    show p ∈ Q ((Fintype.equivFin ι).symm (Fintype.equivFin ι i))
    rw [Equiv.symm_apply_apply]
    exact hi
  · rintro ⟨k, hk⟩
    exact ⟨_, hk⟩

theorem isRect_mono {R R' Q : Finset Cell} (h : R ⊆ R') (hQ : IsRect R Q) : IsRect R' Q := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := hQ
  exact ⟨a, b, c, d, h1, h2, h3, h4.trans h⟩

theorem unionOf_union {A B : Finset Cell} {j k : ℕ} (hA : UnionOf j A) (hB : UnionOf k B) : UnionOf (j + k) (A ∪ B) := by
  obtain ⟨Q, q1, q2⟩ := hA
  obtain ⟨Q', q1', q2'⟩ := hB
  have e : Fintype.card (Fin j ⊕ Fin k) = j + k := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [← e]
  refine unionOf_fintype (fun i : Fin j ⊕ Fin k => Sum.elim Q Q' i) ?_ ?_
  · intro i
    cases i with
    | inl i => exact isRect_mono Finset.subset_union_left (q1 i)
    | inr i => exact isRect_mono Finset.subset_union_right (q1' i)
  · intro p
    constructor
    · intro hp
      rcases Finset.mem_union.1 hp with hp | hp
      · obtain ⟨i, hi⟩ := (q2 p).1 hp
        exact ⟨Sum.inl i, hi⟩
      · obtain ⟨i, hi⟩ := (q2' p).1 hp
        exact ⟨Sum.inr i, hi⟩
    · rintro ⟨i, hi⟩
      cases i with
      | inl i => exact Finset.mem_union_left B ((q2 p).2 ⟨i, hi⟩)
      | inr i => exact Finset.mem_union_right A ((q2' p).2 ⟨i, hi⟩)

theorem unionOf_turn {R : Finset Cell} {k : ℕ} (h : UnionOf k R) (u v : ℤ) : UnionOf k (turn u v R) := by
  obtain ⟨Q, q1, q2⟩ := h
  refine ⟨fun i => turn u v (Q i), fun i => isRect_turn (q1 i) u v, ?_⟩
  rintro ⟨x, y⟩
  refine mem_turn.trans ((q2 _).trans ⟨?_, ?_⟩)
  · rintro ⟨i, hi⟩
    exact ⟨i, mem_turn.2 hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, mem_turn.1 hi⟩

theorem unionOf_box {a b c d : ℤ} (h1 : a < b) (h2 : c < d) : UnionOf 1 (box a b c d) :=
  ⟨fun _ => box a b c d, fun _ => ⟨a, b, c, d, h1, h2, rfl, Finset.Subset.refl _⟩,
    fun _ => ⟨fun hp => ⟨0, hp⟩, fun ⟨_, hp⟩ => hp⟩⟩

/-- If `A` and `B` are connected, and a cell of `A` and a cell of `B` share a side, then `A ∪ B` is connected. -/
theorem connected_union {A B : Finset Cell} (hA : Connected A) (hB : Connected B) {p q : Cell} (hp : p ∈ A)
    (hq : q ∈ B) (h : NextTo p q) : Connected (A ∪ B) := by
  have iA : ∀ x ∈ A, ∀ y ∈ A,
      Relation.ReflTransGen (fun u v => u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ NextTo u v) x y := fun x hx y hy =>
    path_mono (fun u v h => ⟨Finset.mem_union_left B h.1, Finset.mem_union_left B h.2.1, h.2.2⟩) (hA x hx y hy)
  have iB : ∀ x ∈ B, ∀ y ∈ B,
      Relation.ReflTransGen (fun u v => u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ NextTo u v) x y := fun x hx y hy =>
    path_mono (fun u v h => ⟨Finset.mem_union_right A h.1, Finset.mem_union_right A h.2.1, h.2.2⟩) (hB x hx y hy)
  have hp' : p ∈ A ∪ B := Finset.mem_union_left B hp
  have hq' : q ∈ A ∪ B := Finset.mem_union_right A hq
  have s1 : Relation.ReflTransGen (fun u v => u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ NextTo u v) p q :=
    Relation.ReflTransGen.single ⟨hp', hq', h⟩
  have s2 : Relation.ReflTransGen (fun u v => u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ NextTo u v) q p :=
    Relation.ReflTransGen.single ⟨hq', hp', nextTo_symm h⟩
  intro x hx y hy
  rcases Finset.mem_union.1 hx with hx | hx
  · rcases Finset.mem_union.1 hy with hy | hy
    · exact iA x hx y hy
    · exact (iA x hx p hp).trans (s1.trans (iB q hq y hy))
  · rcases Finset.mem_union.1 hy with hy | hy
    · exact (iB x hx q hq).trans (s2.trans (iA p hp y hy))
    · exact iB x hx y hy

/-! ## The region `Q = R ∪ J ∪ Rᵀ` -/

/-- `Q = R ∪ J ∪ Rᵀ` for a region `R` in `[a, b) × [c, d)`, with `J = [a, b) × [d, d + 1 + (b - a))`. The part `Rᵀ`
lies in the columns from `b` on and in the rows of `J` without the first one (`turn_bounds`). -/
def glue (R : Finset Cell) (a b c d : ℤ) : Finset Cell :=
  (R ∪ box a b d (d + 1 + (b - a))) ∪ turn (b - c) (d + 1 - a) R

section Glue
variable {R : Finset Cell} {a b c d : ℤ}

theorem mem_glue {x y : ℤ} : (x, y) ∈ glue R a b c d ↔
    (x, y) ∈ R ∨ ((a ≤ x ∧ x < b) ∧ d ≤ y ∧ y < d + 1 + (b - a)) ∨ (x, y) ∈ turn (b - c) (d + 1 - a) R := by
  show (x, y) ∈ (R ∪ box a b d (d + 1 + (b - a))) ∪ turn (b - c) (d + 1 - a) R ↔ _
  rw [Finset.mem_union, Finset.mem_union, mem_box, or_assoc]

theorem not_mem_glue {x y : ℤ} (h : (x, y) ∉ glue R a b c d) :
    (x, y) ∉ R ∧ ¬ ((a ≤ x ∧ x < b) ∧ d ≤ y ∧ y < d + 1 + (b - a)) ∧ (x, y) ∉ turn (b - c) (d + 1 - a) R :=
  ⟨fun g => h (mem_glue.2 (Or.inl g)), fun g => h (mem_glue.2 (Or.inr (Or.inl g))),
    fun g => h (mem_glue.2 (Or.inr (Or.inr g)))⟩

/-- the place of the part `Rᵀ` -/
theorem turn_bounds (hb : ∀ x y, (x, y) ∈ R → (a ≤ x ∧ x < b) ∧ c ≤ y ∧ y < d) {x y : ℤ}
    (h : (x, y) ∈ turn (b - c) (d + 1 - a) R) : b ≤ x ∧ d + 1 ≤ y ∧ y < d + 1 + (b - a) := by
  have h1 := hb _ _ (mem_turn.1 h)
  omega

/-- If `R` has no corner contacts, then neither has `Q`. -/
theorem glue_noCornerContact (hb : ∀ x y, (x, y) ∈ R → (a ≤ x ∧ x < b) ∧ c ≤ y ∧ y < d) (h : NoCornerContact R) :
    NoCornerContact (glue R a b c d) := by
  have hT := noCornerContact_turn h (b - c) (d + 1 - a)
  intro x y
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨n1, n2, n3⟩ := not_mem_glue h3
    obtain ⟨m1, m2, m3⟩ := not_mem_glue h4
    rcases mem_glue.1 h1 with g1 | g1 | g1
    · have b1 := hb _ _ g1
      rcases mem_glue.1 h2 with g2 | g2 | g2
      · exact (h x y).1 ⟨g1, g2, n1, m1⟩
      · omega
      · have b2 := turn_bounds hb g2
        omega
    · rcases mem_glue.1 h2 with g2 | g2 | g2
      · have b2 := hb _ _ g2
        omega
      · omega
      · have b2 := turn_bounds hb g2
        omega
    · have b1 := turn_bounds hb g1
      rcases mem_glue.1 h2 with g2 | g2 | g2
      · have b2 := hb _ _ g2
        omega
      · omega
      · exact (hT x y).1 ⟨g1, g2, n3, m3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨n1, n2, n3⟩ := not_mem_glue h3
    obtain ⟨m1, m2, m3⟩ := not_mem_glue h4
    rcases mem_glue.1 h1 with g1 | g1 | g1
    · have b1 := hb _ _ g1
      rcases mem_glue.1 h2 with g2 | g2 | g2
      · exact (h x y).2 ⟨g1, g2, n1, m1⟩
      · omega
      · have b2 := turn_bounds hb g2
        omega
    · rcases mem_glue.1 h2 with g2 | g2 | g2
      · have b2 := hb _ _ g2
        omega
      · omega
      · have b2 := turn_bounds hb g2
        omega
    · have b1 := turn_bounds hb g1
      rcases mem_glue.1 h2 with g2 | g2 | g2
      · have b2 := hb _ _ g2
        omega
      · omega
      · exact (hT x y).2 ⟨g1, g2, n3, m3⟩

/-- If `R` is connected and has cells in the rows `c` and `d - 1`, then `Q` is connected. -/
theorem glue_connected (hb : ∀ x y, (x, y) ∈ R → (a ≤ x ∧ x < b) ∧ c ≤ y ∧ y < d) (h : Connected R) {x₀ x₁ : ℤ}
    (h0 : (x₀, c) ∈ R) (h1 : (x₁, d - 1) ∈ R) : Connected (glue R a b c d) := by
  have b0 := hb _ _ h0
  have b1 := hb _ _ h1
  have j1 : (x₁, d) ∈ box a b d (d + 1 + (b - a)) := mem_box.2 (by omega)
  have j2 : (b - 1, x₀ + (d + 1 - a)) ∈ box a b d (d + 1 + (b - a)) := mem_box.2 (by omega)
  have j3 : (b, x₀ + (d + 1 - a)) ∈ turn (b - c) (d + 1 - a) R := by
    refine mem_turn.2 ?_
    have e1 : x₀ + (d + 1 - a) - (d + 1 - a) = x₀ := by omega
    have e2 : b - (b - c) = c := by omega
    rw [e1, e2]
    exact h0
  have n1 : NextTo (x₁, d - 1) (x₁, d) := Or.inr ⟨rfl, Or.inl (sub_add_cancel d 1).symm⟩
  have n2 : NextTo (b - 1, x₀ + (d + 1 - a)) (b, x₀ + (d + 1 - a)) := Or.inl ⟨rfl, Or.inl (sub_add_cancel b 1).symm⟩
  have c1 : Connected (R ∪ box a b d (d + 1 + (b - a))) := connected_union h (box_connected _ _ _ _) h1 j1 n1
  exact connected_union c1 (connected_turn h _ _) (Finset.mem_union_right R j2) j3 n2

/-- The runs of `R` are runs of `Q`. -/
theorem rowRun_glue (hb : ∀ x y, (x, y) ∈ R → (a ≤ x ∧ x < b) ∧ c ≤ y ∧ y < d) {y a' b' : ℤ} (h : RowRun R y a' b') :
    RowRun (glue R a b c d) y a' b' := by
  have h0 := hb _ _ (h.mem a' le_rfl h.lt)
  have out : ∀ x, (x, y) ∉ R → (x, y) ∉ glue R a b c d := by
    intro x hx hx'
    rcases mem_glue.1 hx' with g | g | g
    · exact hx g
    · omega
    · have g' := turn_bounds hb g
      omega
  exact ⟨h.lt, fun x h1 h2 => mem_glue.2 (Or.inl (h.mem x h1 h2)), out _ h.left, out _ h.right⟩

/-- The runs of `R`, moved, are runs of `Q` with rows and columns exchanged. -/
theorem rowRun_transpose_glue (hb : ∀ x y, (x, y) ∈ R → (a ≤ x ∧ x < b) ∧ c ≤ y ∧ y < d) {y a' b' : ℤ}
    (h : RowRun R y a' b') :
    RowRun (transpose (glue R a b c d)) (y + (b - c)) (a' + (d + 1 - a)) (b' + (d + 1 - a)) := by
  have h0 := hb _ _ (h.mem a' le_rfl h.lt)
  have hlt := h.lt
  have key : ∀ x, (x, y + (b - c)) ∈ transpose (glue R a b c d) ↔ (x - (d + 1 - a), y) ∈ R := by
    intro x
    have e : y + (b - c) - (b - c) = y := by omega
    refine mem_transpose.trans (mem_glue.trans ⟨?_, ?_⟩)
    · rintro (g | g | g)
      · have g' := hb _ _ g
        exfalso
        omega
      · exfalso
        omega
      · have g' := mem_turn.1 g
        rw [e] at g'
        exact g'
    · intro g
      refine Or.inr (Or.inr (mem_turn.2 ?_))
      rw [e]
      exact g
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro x h1 h2
    exact (key x).2 (h.mem _ (by omega) (by omega))
  · intro g
    have g' := (key _).1 g
    have e : a' + (d + 1 - a) - 1 - (d + 1 - a) = a' - 1 := by omega
    rw [e] at g'
    exact h.left g'
  · intro g
    have g' := (key _).1 g
    have e : b' + (d + 1 - a) - (d + 1 - a) = b' := by omega
    rw [e] at g'
    exact h.right g'

end Glue

/-- Let `R` be a connected region without corner contacts, a union of `k` rectangles, and let every pair in `S` be
a run of `R`. Then there is another connected region `Q` without corner contacts, a union of `2 k + 1`
rectangles, for which Partition/Extend yields at least `|S|` rectangles in both directions. -/
theorem exists_both {R : Finset Cell} {k : ℕ} (hne : R.Nonempty) (h1 : Connected R) (h2 : NoCornerContact R)
    (h3 : UnionOf k R) (S : Finset (ℤ × ℤ)) (h4 : ∀ z ∈ S, ∃ y, RowRun R y z.1 z.2) :
    ∃ Q : Finset Cell, Q.Nonempty ∧ Connected Q ∧ NoCornerContact Q ∧ UnionOf (2 * k + 1) Q ∧
      S.card ≤ pBar Q ∧ S.card ≤ pBar (transpose Q) := by
  classical
  obtain ⟨⟨x₀, c⟩, m0, l0⟩ := Finset.exists_min_image R (fun p => p.2) hne
  obtain ⟨⟨x₁, d⟩, m1, l1⟩ := Finset.exists_max_image R (fun p => p.2) hne
  obtain ⟨⟨a, y₂⟩, m2, l2⟩ := Finset.exists_min_image R (fun p => p.1) hne
  obtain ⟨⟨b, y₃⟩, m3, l3⟩ := Finset.exists_max_image R (fun p => p.1) hne
  have hb : ∀ x y, (x, y) ∈ R → (a ≤ x ∧ x < b + 1) ∧ c ≤ y ∧ y < d + 1 := by
    intro x y h
    have g0 : c ≤ y := l0 (x, y) h
    have g1 : y ≤ d := l1 (x, y) h
    have g2 : a ≤ x := l2 (x, y) h
    have g3 : x ≤ b := l3 (x, y) h
    omega
  have hab := (hb _ _ m0).1
  have m1' : (x₁, d + 1 - 1) ∈ R := by
    rw [add_sub_cancel_right]
    exact m1
  refine ⟨glue R a (b + 1) c (d + 1), ⟨(x₀, c), mem_glue.2 (Or.inl m0)⟩, glue_connected hb h1 m0 m1',
    glue_noCornerContact hb h2, ?_, ?_, ?_⟩
  · have e : 2 * k + 1 = k + 1 + k := by omega
    rw [e]
    exact unionOf_union (unionOf_union h3 (unionOf_box (by omega) (by omega))) (unionOf_turn h3 _ _)
  · exact card_le_pBar S fun z hz => (h4 z hz).imp fun _ h => rowRun_glue hb h
  · have inj : Function.Injective fun z : ℤ × ℤ => (z.1 + (d + 1 + 1 - a), z.2 + (d + 1 + 1 - a)) := by
      intro z z' e
      have e1 : z.1 + (d + 1 + 1 - a) = z'.1 + (d + 1 + 1 - a) := congrArg Prod.fst e
      have e2 : z.2 + (d + 1 + 1 - a) = z'.2 + (d + 1 + 1 - a) := congrArg Prod.snd e
      exact Prod.ext (by omega) (by omega)
    rw [← Finset.card_image_of_injective S inj]
    refine card_le_pBar _ fun z hz => ?_
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y, hy⟩ := h4 z' hz'
    exact ⟨y + (b + 1 - c), rowRun_transpose_glue hb hy⟩

/-! ## Theorem 5.1 -/

theorem H_nonneg (n : ℕ) : 0 ≤ H n := by
  induction n with
  | zero =>
    have h : H 0 = 0 := Finset.sum_range_zero _
    rw [h]
  | succ n ih =>
    rw [H_succ]
    positivity

/-- The regions `Q_m`: unions of `2 k + 1` rectangles with `2 ≤ k ≤ 2^(2^m)`, for which both `p̄` and `p̄'` are at
least `(1 + H (m + 1) / 2) * k`. -/
theorem both_numbers (m : ℕ) : ∃ (Q : Finset Cell) (k : ℕ), Q.Nonempty ∧ Connected Q ∧ NoCornerContact Q ∧
    UnionOf (2 * k + 1) Q ∧ 2 ≤ k ∧ k ≤ 2 ^ 2 ^ m ∧
    (1 + H (m + 1) / 2) * (k : ℚ) ≤ (pBar Q : ℚ) ∧ (1 + H (m + 1) / 2) * (k : ℚ) ≤ (pBar (transpose Q) : ℚ) := by
  have hP : (plans m).Good := plans_good m
  obtain ⟨e1, _, e3⟩ := plans_numbers m
  obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ := exists_both (Plan.region_nonempty hP) (Plan.region_connected hP)
    (Plan.region_noCornerContact hP) (Plan.region_unionOf hP) (plans m).D
    fun z hz => ((Plan.mem_D hP).1 hz).imp fun _ h => h.rowRun hP
  have hN : 0 < Fintype.card (plans m).N := Fintype.card_pos_iff.2 hP.neN
  have h2 := plans_runs m
  have h3 : (Fintype.card (plans m).I : ℚ) = 2 * (Fintype.card (plans m).N : ℚ) := by exact_mod_cast e1
  have h4 : (1 + H (m + 1) / 2) * (Fintype.card (plans m).I : ℚ)
      = (2 + H (m + 1)) * (Fintype.card (plans m).N : ℚ) := by rw [h3]; ring
  have h5 : ((plans m).D.card : ℚ) ≤ (pBar Q : ℚ) := by exact_mod_cast q5
  have h6 : ((plans m).D.card : ℚ) ≤ (pBar (transpose Q) : ℚ) := by exact_mod_cast q6
  refine ⟨Q, Fintype.card (plans m).I, q1, q2, q3, q4, by omega, e3, ?_, ?_⟩
  · rw [h4]
    exact h2.trans h5
  · rw [h4]
    exact h2.trans h6

/-- **Theorem 5.1.** It follows from `θ ≤ 2 k + 1 ≤ 5/2 * k`. -/
theorem bothGrowth : BothGrowth := by
  intro m
  obtain ⟨Q, k, q1, q2, q3, q4, q5, _, q7, q8⟩ := both_numbers m
  refine ⟨Q, q1, q2, q3, ?_⟩
  have h1 : theta Q ≤ 2 * k + 1 := theta_le q4
  have h2 : 2 * theta Q ≤ 5 * k := by omega
  have h3 : 2 * (theta Q : ℚ) ≤ 5 * (k : ℚ) := by exact_mod_cast h2
  have h4 : 0 ≤ (1 + H (m + 1) / 2) / 5 := by
    have h := H_nonneg (m + 1)
    positivity
  have h5 : (1 + H (m + 1) / 2) / 5 * (2 * (theta Q : ℚ)) ≤ (1 + H (m + 1) / 2) / 5 * (5 * (k : ℚ)) :=
    mul_le_mul_of_nonneg_left h3 h4
  have h6 : 2 / 5 * (1 + H (m + 1) / 2) * (theta Q : ℚ) = (1 + H (m + 1) / 2) / 5 * (2 * (theta Q : ℚ)) := by ring
  have h7 : (1 + H (m + 1) / 2) / 5 * (5 * (k : ℚ)) = (1 + H (m + 1) / 2) * (k : ℚ) := by ring
  rw [h7] at h5
  rw [h6]
  exact le_min (h5.trans q7) (h5.trans q8)

/-- A nonempty region needs at least one rectangle. -/
theorem theta_pos {R : Finset Cell} (h : R.Nonempty) : 0 < theta R := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨Q, _, hQ⟩ := unionOf_theta R
  obtain ⟨i, _⟩ := (hQ p).1 hp
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

/-- **No constant factor is possible, even if the better one of the two covers is taken.** This is Theorem 5.1
for `m = 2^(10 c) - 1`. -/
theorem bothUnbounded : BothUnbounded := by
  intro c
  obtain ⟨R, h1, h2, h3, h4⟩ := bothGrowth (2 ^ (10 * c) - 1)
  refine ⟨R, h1, h2, h3, ?_⟩
  have h5 : 2 ^ (10 * c) - 1 + 1 = 2 ^ (10 * c) := Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)
  rw [h5] at h4
  have h6 := H_two_pow (10 * c)
  have h7 : (0 : ℚ) < (theta R : ℚ) := by exact_mod_cast theta_pos h1
  have h8 : (c : ℚ) < 2 / 5 * (1 + H (2 ^ (10 * c)) / 2) := by
    push_cast at h6
    linarith
  have h9 : (c : ℚ) * (theta R : ℚ) < 2 / 5 * (1 + H (2 ^ (10 * c)) / 2) * (theta R : ℚ) := mul_lt_mul_of_pos_right h8 h7
  have h10 : ((c * theta R : ℕ) : ℚ) < (pBar R : ℚ) := by
    push_cast
    exact h9.trans_le (h4.trans (min_le_left _ _))
  have h11 : ((c * theta R : ℕ) : ℚ) < (pBar (transpose R) : ℚ) := by
    push_cast
    exact h9.trans_le (h4.trans (min_le_right _ _))
  exact lt_min (by exact_mod_cast h10) (by exact_mod_cast h11)

end RectangleCovers
