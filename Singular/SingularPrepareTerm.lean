import SingularPrepareNames
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


structure Term (P : Type) [Preorder P] (ν Δ : Cardinal.{0}) where
  graph : P → Ix ν → Ix Δ → Prop
  down : ∀ {q p}, q ≤ p → ∀ {i y}, graph p i y → graph q i y
  single : ∀ {t i y z}, graph t i y → graph t i z → y = z
  small : ∀ p, ∃ q ≤ p, ∃ b : Ix ν, ∀ t ≤ q, ∀ i y, graph t i y → i < b

variable {u v w : Term P ν Δ}

def Extends (p : P) (u v : Term P ν Δ) :=
  ∀ t ≤ p, ∀ i y, v.graph t i y → u.graph t i y

theorem Extends.trans (a : Extends q u v) (l : q ≤ p) (b : Extends p v w) :
    Extends q u w := fun t k i y h => a t k i y (b t (k.trans l) i y h)

instance : Preorder (Term P ν Δ) where
  le u v := ∀ t i y, v.graph t i y → u.graph t i y
  le_refl := fun _ _ _ _ => id
  le_trans := fun _ _ _ a b t i y m => a _ _ _ (b t i y m)

def Term.blank (i : ℵ₀ ≤ ν) : Term P ν Δ where
  graph := fun _ _ _ => False
  down := fun _ => id
  single := fun h => h.elim
  small := fun q => ⟨q,le_rfl,(Continuum.Index.nonempty i).some,fun _ _ _ _ t => t.elim⟩

theorem through (reg : RegularIn ν P) (lt : μ < ν) : Through μ (Term P ν Δ) := by
  intro J f s dir
  let g (t : P) (i : Ix ν) (y : Ix Δ) := ∃ j, (f j).graph t i y
  have cut (p : P) : ∃ q ≤ p, ∃ b : Ix ν, ∀ t ≤ q, ∀ i y, g t i y → i < b := by
    let D (j : J) (u : P) (b : Ix ν) :=
      ∀ t ≤ u, ∀ i y, (f j).graph t i y → i < b
    obtain ⟨q,l,z,r⟩ := bound (p := p) reg (s.trans_lt lt) D (fun j q _ => (f j).small q)
    refine ⟨q,l,z,?_⟩
    rintro t a i y ⟨j,h⟩
    obtain ⟨v,c,u,b,m,k,d⟩ := r j t a
    exact (d v b i y ((f j).down c h)).trans k
  refine ⟨⟨g,?_,?_,cut⟩, fun j t i y h => ⟨j,h⟩⟩
  · rintro q p l i y ⟨j,h⟩
    exact ⟨j,(f j).down l h⟩
  rintro t i y z ⟨a,h⟩ ⟨b,k⟩
  obtain ⟨m,d,e⟩ := dir a b
  exact (f m).single (d t i y h) (e t i z k)

end Singular.Wide.Prepare
end
