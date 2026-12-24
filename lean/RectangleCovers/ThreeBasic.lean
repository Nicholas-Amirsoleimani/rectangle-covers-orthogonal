module

public import RectangleCovers.Boxes
public import RectangleCovers.ThreeStatement

/-! # Antirectangles, and cells that do not lie in a common rectangle

`α` is a true maximum (`exists_anti`, `le_alpha`). Two cells do not lie in a common rectangle in `R` if the box that
they span contains a cell outside `R` (`apart_of_gap`). -/

@[expose] public section

noncomputable section

namespace RectangleCovers

/-- An antirectangle has at most as many cells as the region. -/
theorem anti_card_le {R A : Finset Cell} (h : IsAnti R A) : A.card ≤ R.card := Finset.card_le_card h.1

theorem anti_bdd (R : Finset Cell) : BddAbove {k | ∃ A, IsAnti R A ∧ A.card = k} := by
  refine ⟨R.card, ?_⟩
  rintro k ⟨A, hA, rfl⟩
  exact anti_card_le hA

/-- Every antirectangle has at most `α(R)` cells. -/
theorem le_alpha {R A : Finset Cell} (h : IsAnti R A) : A.card ≤ alpha R := le_csSup (anti_bdd R) ⟨A, h, rfl⟩

/-- Some antirectangle has `α(R)` cells. -/
theorem exists_anti (R : Finset Cell) : ∃ A, IsAnti R A ∧ A.card = alpha R := by
  have h0 : IsAnti R ∅ := ⟨Finset.empty_subset R, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  exact Nat.sSup_mem (s := {k | ∃ A, IsAnti R A ∧ A.card = k}) ⟨_, ∅, h0, rfl⟩ (anti_bdd R)

/-- If no antirectangle has more than `k` cells, then `α(R) ≤ k`. -/
theorem alpha_le {R : Finset Cell} {k : ℕ} (h : ∀ A, IsAnti R A → A.card ≤ k) : alpha R ≤ k := by
  obtain ⟨A, hA, e⟩ := exists_anti R
  rw [← e]
  exact h A hA

/-- No rectangle in `R` contains both `p` and `q`. -/
def Apart (R : Finset Cell) (p q : Cell) : Prop := ¬ ∃ Q, IsRect R Q ∧ p ∈ Q ∧ q ∈ Q

theorem Apart.symm {R : Finset Cell} {p q : Cell} (h : Apart R p q) : Apart R q p :=
  fun ⟨Q, h1, h2, h3⟩ => h ⟨Q, h1, h3, h2⟩

theorem Apart.ne {R : Finset Cell} {p q : Cell} (h : Apart R p q) (hp : p ∈ R) : p ≠ q := by
  rintro rfl
  exact h ⟨{p}, isRect_cell hp, Finset.mem_singleton_self p, Finset.mem_singleton_self p⟩

/-- If a cell `(a, b)` outside `R` lies in the box spanned by two cells, then no rectangle in `R` contains both cells. -/
theorem apart_of_gap {R : Finset Cell} {x y x' y' a b : ℤ} (h : (a, b) ∉ R)
    (h1 : (x ≤ a ∧ a ≤ x') ∨ (x' ≤ a ∧ a ≤ x)) (h2 : (y ≤ b ∧ b ≤ y') ∨ (y' ≤ b ∧ b ≤ y)) :
    Apart R (x, y) (x', y') := by
  rintro ⟨Q, ⟨x0, x1, y0, y1, _, _, rfl, hs⟩, hp, hq⟩
  have hp' := mem_box.1 hp
  have hq' := mem_box.1 hq
  exact h (hs (mem_box.2 (by omega)))

/-- A family of cells of `R`, any two of which do not lie in a common rectangle, has at most `α(R)` members. -/
theorem card_le_alpha {ι : Type} [Fintype ι] {R : Finset Cell} (f : ι → Cell) (hf : ∀ i, f i ∈ R)
    (h : ∀ i j, i ≠ j → Apart R (f i) (f j)) : Fintype.card ι ≤ alpha R := by
  classical
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hne
    exact (h i j hne).ne (hf i) e
  have hA : IsAnti R (Finset.univ.image f) := by
    constructor
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
      exact hf i
    · intro p hp q hq hpq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq
      exact h i j fun e => hpq (congrArg f e)
  have h1 := le_alpha hA
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h1
  exact h1

/-- An antirectangle has at most one cell in every rectangle. -/
theorem IsAnti.card_rect {R A Q : Finset Cell} (h : IsAnti R A) (hQ : IsRect R Q) {B : Finset Cell}
    (hB : B ⊆ A) (hBQ : B ⊆ Q) : B.card ≤ 1 := by
  refine Finset.card_le_one.2 fun p hp q hq => ?_
  by_contra hne
  exact h.2 p (hB hp) q (hB hq) hne ⟨Q, hQ, hBQ hp, hBQ hq⟩

/-! ## Paths -/

/-- `p` and `q` are joined by a path of cells of `R`. -/
def Joined (R : Finset Cell) (p q : Cell) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ R ∧ v ∈ R ∧ NextTo u v) p q

theorem Joined.symm {R : Finset Cell} {p q : Cell} (h : Joined R p q) : Joined R q p := by
  have h1 : ∀ u v : Cell, (u ∈ R ∧ v ∈ R ∧ NextTo u v) → (v ∈ R ∧ u ∈ R ∧ NextTo v u) := by
    rintro u v ⟨hu, hv, h2⟩
    refine ⟨hv, hu, ?_⟩
    rcases h2 with ⟨e, h3⟩ | ⟨e, h3⟩
    · exact Or.inl ⟨e.symm, h3.symm⟩
    · exact Or.inr ⟨e.symm, h3.symm⟩
  unfold Joined at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ h2 ih =>
    have h3 : Relation.ReflTransGen (fun u v => u ∈ R ∧ v ∈ R ∧ NextTo u v) c b :=
      Relation.ReflTransGen.single (h1 _ _ h2)
    exact h3.trans ih

theorem Joined.trans {R : Finset Cell} {p q r : Cell} (h1 : Joined R p q) (h2 : Joined R q r) : Joined R p r :=
  Relation.ReflTransGen.trans h1 h2

/-- Two cells of a rectangle in `R` are joined. -/
theorem joined_box {R : Finset Cell} {a b c d : ℤ} (h : box a b c d ⊆ R) {p q : Cell} (hp : p ∈ box a b c d)
    (hq : q ∈ box a b c d) : Joined R p q :=
  path_mono (fun _ _ h1 => ⟨h h1.1, h h1.2.1, h1.2.2⟩) (box_connected a b c d p hp q hq)

end RectangleCovers
