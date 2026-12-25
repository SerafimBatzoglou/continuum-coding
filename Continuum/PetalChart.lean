import Continuum.Petals

/-! # Numbering every potential petal before the final countable choice -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {P R V I J X Y : Type} [Preorder P] [Preorder R]
    {s : I → Set V} {idx : I → Kappa} {a : I → P} {root : Set V} {p : P}

open Function

/-- Petals on incompatible conditions may overlap. Only the selected
family needs the full disjointness of a chart. -/
structure Layout (I V : Type) where
  R : Type
  L : Type
  root_small : Countable R
  list_small : Countable L
  single : I → (R ⊕ L) ↪ V
  same : ∀ i j x, single i (.inl x) = single j (.inl x)

namespace Layout
attribute [instance] root_small list_small
variable (c : Layout I V)

abbrev Single := c.R ⊕ c.L
abbrev Triple := c.R ⊕ (Fin 3 × c.L)
def list (i : I) (l : c.L) := c.single i (.inr l)
def sub (e : J → I) : Layout J V :=
  ⟨c.R,c.L,c.root_small,c.list_small,c.single ∘ e,fun _ _ => c.same _ _⟩

def Separate (f : J → I) :=
  ∀ i j, i ≠ j → ∀ l m, c.list (f i) l ≠ c.list (f j) m

def Fits (t : I → Set V) (r : Set V) :=
  (∀ i, range (c.single i) = t i) ∧ (∀ i l, c.list i l ∉ r)

theorem Fits.sub {c : Layout I V} {t r} (h : c.Fits t r) (f : J → I) :
    (c.sub f).Fits (t ∘ f) r := ⟨fun _ => h.1 _,fun _ => h.2 _⟩

theorem Fits.separate {c : Layout I V} {t r} (h : c.Fits t r)
    {f : J → I} (apart : Apart t r f) : c.Separate f := by
  intro i j d l m e
  have mem (k y) : c.list k y ∈ t k := (h.1 k) ▸ mem_range_self (Sum.inr y)
  exact h.2 _ _ (apart i j d ⟨mem _ l,e.symm ▸ mem _ m⟩)

variable {c} [Nonempty J] {f : J → I}
def Separate.chart (h : c.Separate f) : Chart J V := by
  let o := Classical.arbitrary J
  let u : c.R ⊕ (J × c.L) → V := Sum.elim
    (fun r => c.single (f o) (.inl r)) (fun x => c.list (f x.1) x.2)
  have inj : Injective u := by
    rintro (x|⟨i,x⟩) (y|⟨j,y⟩) eq
    · exact congrArg Sum.inl (Sum.inl.inj ((c.single _).injective eq))
    · change c.single (f o) _ = c.single (f j) _ at eq
      rw [c.same (f o) (f j)] at eq
      cases (c.single _).injective eq
    · change c.single (f i) _ = c.single (f o) _ at eq
      rw [c.same (f o) (f i)] at eq
      cases (c.single _).injective eq
    · have d : i = j := by_contra fun n => h i j n x y eq
      subst j
      have e : x = y := Sum.inr.inj ((c.single (f i)).injective eq)
      rw [e]
  exact ⟨c.R,c.L,c.root_small,c.list_small,⟨u,inj⟩⟩

theorem Separate.single_eq (h : c.Separate f) (j : J) :
    h.chart.single j = c.single (f j) := by
  ext x
  cases x with
  | inl x => exact c.same _ _ x
  | inr => rfl

end Layout



theorem Plenty.layout (h : Plenty s idx a root p) (A : Arithmetic ℵ₁ (ℵ_ 2))
    (f : Factors (ℵ_ 2) P) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (t : I → Set X) (sm : ∀ i, (t i).Countable) (u : X → V)
    (agree : ∀ i, t i = u ⁻¹' s i) :
    ∃ q ≤ p, ∃ (J : Type) (g : J ↪ I) (c : Layout J X),
      Plenty (s ∘ g) (idx ∘ g) (a ∘ g) root q ∧ c.Fits (t ∘ g) (u ⁻¹' root) := by
  let r := u ⁻¹' root
  let d (i : I) := t i \ r
  have num (i : I) : ∃ e : d i → ℕ, Injective e := by
    let _ := ((sm i).mono (show d i ⊆ t i from sdiff_subset)).to_subtype
    exact Countable.exists_injective_nat _
  choose e inj using num
  obtain ⟨q,k,J,g,l,b,v⟩ := h.chooseKey A f (fun i => range (e i)) (by rw [mk_set,mk_nat,ch])
  have inc (j) : r ⊆ t (g j) := by
    rw [agree]
    exact preimage_mono (v j).2
  let z (j : J) : l ≃ d (g j) := (Equiv.cast
    (congrArg (fun w : Set ℕ => ↥w) (v j).1.symm)).trans (Equiv.ofInjective _ (inj _)).symm
  let m (j : J) : r ⊕ l → X := Sum.elim Subtype.val (fun y => (z j y).val)
  have hi (j) : Injective (m j) := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact ((z j y).property.2 ((show x.val = (z j y).val from h) ▸ x.property)).elim
    · exact ((z j x).property.2 ((show y.val = (z j x).val from h.symm) ▸ y.property)).elim
    · exact congrArg Sum.inr ((z j).injective (Subtype.ext h))
  obtain ⟨j,_⟩ := b.one
  let c : Layout J X := ⟨r,l,((sm _).mono (inc j)).to_subtype,inferInstance,
    fun i => ⟨m i,hi i⟩,fun _ _ _ => rfl⟩
  refine ⟨q,k,J,g,c,b,?_,fun i y => (z i y).property.2⟩
  intro i
  ext x
  constructor
  · rintro ⟨y|y,rfl⟩
    · exact inc i y.property
    · exact (z i y).property.1
  · intro hx
    by_cases d' : x ∈ r
    · exact ⟨.inl ⟨x,d'⟩,rfl⟩
    · let w : d (g i) := ⟨x,hx,d'⟩
      exact ⟨.inr ((z i).symm w),congrArg Subtype.val ((z i).apply_symm_apply w)⟩

end Continuum.Preparation
end
