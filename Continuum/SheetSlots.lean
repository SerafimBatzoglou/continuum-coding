import Continuum.SheetJoin
import Continuum.BitArrays

/-! # Names for the bounded rows and visits in a partial table -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


namespace Sheet
variable {a c : Sheet E D}


open scoped Classical
variable {τ ν : Cardinal.{0}} {I J : Type}

def embedding (S : Set I) (sz : #S ≤ τ) : S ↪ Index τ :=
  Classical.choice ((le_def _ _).mp (sz.trans_eq (mk_ord_toType τ).symm))

def slot (inf : ℵ₀ ≤ τ) (S : Set I) (sz : #S ≤ τ) (i : I) : Index τ :=
  if m : i ∈ S then embedding S sz ⟨i,m⟩ else Classical.choice (Index.nonempty inf)

theorem slot_inj (inf : ℵ₀ ≤ τ) (S : Set I) (sz : #S ≤ τ) :
    InjOn (slot inf S sz) S := by
  intro a u b v e
  simp only [slot,dite_eq_left u,dite_eq_left v] at e
  exact congrArg Subtype.val ((embedding S sz).injective e)

abbrev Catalog (P : Type) [Preorder P] (κ τ : Cardinal.{0}) :=
  Index κ → Index τ → Index τ → Value P

def Complete (B : Catalog P κ τ) :=
  ∀ (X : Index τ → Index τ → Value P) (p : P),
    ∃ q ≤ p, ∃ j, ∀ a b, Same q (B j a b) (X a b)

omit [Nonempty P] in
theorem code {B : Catalog P κ τ} (all : Complete B)
    (inf : ℵ₀ ≤ τ) {A : Set I} {T : Set J} (a : #A ≤ τ) (t : #T ≤ τ)
    (X : I → J → Value P) (p : P) :
    ∃ q ≤ p, ∃ j, ∀ i ∈ A, ∀ k ∈ T,
      Same q (B j (slot inf A a i) (slot inf T t k)) (X i k) := by
  let Y (s u : Index τ) :=
    ⨆ i : A, ⨆ k : T, Value.const P
      (slot inf A a i.val = s ∧ slot inf T t k.val = u) ⊓ X i.val k.val
  obtain ⟨q,l,j,h⟩ := all Y p
  refine ⟨q,l,j,fun i m k n r d => (h _ _ r d).trans ?_⟩
  constructor
  · intro b
    apply Value.regular
    intro v g
    obtain ⟨w,e,x,f⟩ := (some_at ..).mp b v g
    obtain ⟨z,o,y,⟨u,t'⟩,c⟩ := (some_at ..).mp f w le_rfl
    have eq := slot_inj inf A a x.property m u
    have eq' := slot_inj inf T t y.property n t'
    rw [eq,eq'] at c
    exact ⟨z,o.trans e,c⟩
  · intro b
    exact (some_at ..).mpr fun v g =>
      ⟨v,le_rfl,⟨i,m⟩,(some_at ..).mpr fun w e =>
        ⟨w,le_rfl,⟨k,n⟩,⟨rfl,rfl⟩,Value.down _ (e.trans g) b⟩⟩

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
