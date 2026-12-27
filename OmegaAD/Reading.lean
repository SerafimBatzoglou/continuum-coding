import OmegaAD.Coverage

/-! Interpretation after evaluating mixed rows. X and Y are the old
sheet and promise alphabets. No injectivity, and in particular no
absoluteness of equality of two named promises, is required. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Set OmegaAD.Tree OmegaAD.Spec Neutral.Long

structure Reading (X Y : Type) where
  start : Y → I
  dim : Y → ℕ
  row : Y → I → Leaf
  ht : X → I
  pay : X → I → ℕ → ℚ
  off : ∀ x a, ht x < a → ∀ i, pay x a i = 0
  book : X → Set Y
  few : ∀ x, (book x).Countable

namespace Reading
variable {X Y : Type} (d : Reading X Y)

def scroll (y : Y) : Scroll Unit :=
  ⟨d.start y,d.dim y,fun a => Mix.Name.pure (d.row y a)⟩

def sheet (x : X) : Sheet Unit :=
  ⟨d.ht x,d.pay x,d.off x,d.scroll '' d.book x,(d.few x).image _⟩

structure Full : Prop where
  rows : ∀ a n f, ∃ y, d.start y = a ∧ d.dim y = n ∧ d.row y = f
  books : ∀ a g, (∀ b, a < b → ∀ i, g b i = (0 : ℚ)) →
    ∀ s : Set Y, s.Countable → ∃ x, d.ht x = a ∧ d.pay x = g ∧ d.book x = s

theorem onto (h : d.Full) : Function.Surjective (Option.map d.sheet) := by
  have hit (Γ : Scroll Unit) : ∃ y, d.scroll y = Γ := by
    have each (a : I) : ∃ u, Γ.row a = Mix.Name.pure u := by
      obtain ⟨⟨⟩,_,u,m⟩ := (Γ.row a).total ()
      exact ⟨u,pure_eq m⟩
    choose f hf using each
    obtain ⟨y,t,k,e⟩ := h.rows Γ.start Γ.dim f
    refine ⟨y,?_⟩
    rw [scroll,t,k,e,show (fun a => Mix.Name.pure (f a)) = Γ.row from
      funext fun a => (hf a).symm]
  choose w hw using hit
  rintro (_|z)
  · exact ⟨none,rfl⟩
  obtain ⟨x,t,k,e⟩ := h.books z.ht z.pay z.off _ (z.few.image w)
  refine ⟨some x,congrArg some ?_⟩
  have b : (d.sheet x).book = z.book := by
    simp [sheet,e,image_image,hw]
  change Sheet.mk (d.ht x) (d.pay x) (d.off x) (d.sheet x).book (d.sheet x).few = z
  congr

def good (R : Rel Unit) (y : Y) :=
  0 < d.dim y ∧ (∀ a, (d.scroll y).Legal a (d.row y a)) ∧
    ∀ a b, d.start y ≤ a → a < b → ∀ f : ℕ → ℕ,
      (∀ z, (R a (f z) b z).atCond ()) →
      (fun H => Word.map f '' H) '' (d.row y b).val = (d.row y a).val

theorem readsGood (R : Rel Unit) (y : Y) :
    (d.scroll y).Good R () ↔ d.good R y := by
  constructor
  · intro h
    exact ⟨h.pos,fun a => h.valid _ le_rfl a _ rfl,fun a b s l f k =>
      h.coherent _ le_rfl a b s l (d.row y a) (d.row y b) rfl rfl f k⟩
  · rintro ⟨t,m,k⟩
    refine ⟨t,?_,?_⟩
    · rintro ⟨⟩ _ a u (e : d.row y a = u)
      exact e ▸ m a
    · rintro ⟨⟩ _ a b s l u v (e : d.row y a = u) (i : d.row y b = v) f h
      rw [← e,← i]
      exact k a b s l f h

def ready (R : Rel Unit) (x : X) :=
  (∀ a i b j, b ≤ d.ht x → (R a i b j).atCond () → d.pay x a i < d.pay x b j) ∧
  (∀ y ∈ d.book x, d.good R y) ∧ (∀ y ∈ d.book x, d.start y ≤ d.ht x) ∧
  ∀ y ∈ d.book x, ∀ H ∈ (d.row y (d.ht x)).val, Fulfills H (d.pay x (d.ht x))

theorem readsReady (R : Rel Unit) (x : X) :
    (d.sheet x).Ready R () ↔ d.ready R x := by
  constructor
  · intro h
    exact ⟨h.strict _ le_rfl,fun y m => (d.readsGood R y).mp
      (h.good _ (mem_image_of_mem _ m)),fun _ m => h.early _ (mem_image_of_mem _ m),
      fun y m => h.honors _ le_rfl _ (mem_image_of_mem _ m) (d.row y (d.ht x)) rfl⟩
  · rintro ⟨s,g,e,h⟩
    refine ⟨fun _ _ => s,?_,?_,?_⟩
    · rintro _ ⟨y,m,rfl⟩
      exact (d.readsGood R y).mpr (g y m)
    · rintro _ ⟨y,m,rfl⟩
      exact e y m
    · rintro ⟨⟩ _ _ ⟨y,m,rfl⟩ u (k : d.row y (d.ht x) = u)
      rw [← k]
      exact h y m

end Reading
end OmegaAD.CS
