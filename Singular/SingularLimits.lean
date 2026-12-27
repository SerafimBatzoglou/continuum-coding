import SingularSharp
/-! Connections to the earlier receipt and limits of the method. -/
noncomputable section
namespace Singular.Obstructions
open Continuum Language Godel Cardinal Inner Ordinal SingularHeight
variable {δ : Cardinal.{0}}

theorem earlier (j : ModelTheorem) (Q : Read.Queries)
    (h : (Recipe.sentence Q).holds (Rel (Height.At (ℵ_ (ω+1))))) :
    (Read.formula Q).holds (Rel (Height.At (ℵ_ (ω+1)))) := by
  obtain ⟨f,A,a,u,b⟩ := Recipe.consequence Q h
  exact (Godel.actual _).mpr ⟨f,fun _ _ m n => (u _ m).trans (u _ n).symm,
    fun x => ⟨A,a,covered j (b x)⟩⟩

theorem noEarlier (j : ModelTheorem) (r : Martin) (h : Measurable δ) (l : K < δ)
    (Q : Read.Queries) :
    ¬ (Read.formula Q).holds (Rel (Height.At (ℵ_ (ω+1)))) := by
  intro ok
  obtain ⟨_,one,all⟩ := (Godel.actual _).mp ok
  obtain ⟨A,a,_⟩ := all top
  have subA := ((Read.works Q _).mp a).1.1
  obtain ⟨t,g,c⟩ := omission j r (aleph0_le_aleph _) h l subA
  obtain ⟨B,b,z⟩ := all ⟨t,sub g top.property⟩
  exact c (one B A b a ▸ z)

def Unbounded := ∀ κ : Cardinal.{0}, ∃ δ, κ < δ ∧ Measurable δ

theorem unbounded (j : ModelTheorem) (r : Martin) (m : Unbounded)
    (Q : Read.Queries) :
    ¬ (Recipe.sentence Q).holds (Rel (Height.At (ℵ_ (ω+1)))) ∧
    ¬ (Shared.tau Q Shared.receipt).holds (Rel (Height.At (ℵ_ (ω+1)))) := by
  obtain ⟨δ,l,h⟩ := m K
  exact ⟨noSentence j r h l Q,fun t => noEarlier j r h l Q ((Shared.equivalent Q).mp t)⟩

end Singular.Obstructions

namespace SingularHull
open Cardinal Continuum Continuum.Language
/- Any catalog of formulas with fixed domains of applicability can realize at
most one height per formula, with realization tested in the given universe. -/
theorem boundCatalog {I A : Type} {U E : I → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (E i)]
    (φ : ∀ i, PiTwo (U i) (E i)) (idx : A → Cardinal.{0}) (dist : Function.Injective idx)
    (inf : ∀ a, ℵ₀ ≤ idx a) (cover : ∀ a, ∃ i, Determines (φ i) (idx a) ∧
      (φ i).holds (Rel (Height.At (Order.succ (idx a))))) : #A ≤ #I := by
  choose f d t using cover
  apply mk_le_of_injective (f := f)
  intro a b e
  apply dist
  rcases lt_trichotomy (idx a) (idx b) with l|l|l
  · exact (impossible _ (inf a) l (e ▸ d a) (d b) (t b)).elim
  · exact l
  · exact (impossible _ (inf b) l (e.symm ▸ d b) (d a) (t a)).elim

end SingularHull
end
