import SingularPrepareDescend
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


open SingularProduct.Moving.Bound
variable {R : J → Y → Prop}

open First (Ceiling FirstLimit step band)
variable {j : ℕ} {δ : Ordinal.{0}}

open SingularProduct.Moving
open SmallName Internal Singular.Factors
variable {Q D : Type} [Preorder Q] [Preorder D]

def joinProj (π : Projection D P) (σ : Projection P Q) : Projection D Q where
  proj x := σ.proj (π.proj x)
  mono := fun _ _ k => σ.mono (π.mono k)
  lift x q k := by
    obtain ⟨t,l,m⟩ := σ.lift _ _ k
    obtain ⟨w,a,b⟩ := π.lift _ _ l
    exact ⟨w,a,(σ.mono b).trans m⟩

def Calculus (ν Δ : Cardinal.{0}) (π : Projection P Q) :=
  ∀ α β : Ordinal.{0}, ∀ x : P,
    (onto α β x ↔ onto (stretch ν Δ α) β (π.proj x)) ∧
    (cof α β x ↔ cof (stretch ν Δ α) β (π.proj x))

def Values (ν Δ : Cardinal.{0}) (π : Projection P Q) :=
  ∀ α β : Ordinal.{0},
    surjection P α β = BooleanTest.pull π (surjection Q (stretch ν Δ α) β) ∧
    cofinalMap P α β = BooleanTest.pull π (cofinalMap Q (stretch ν Δ α) β)

theorem hasValue {B : Type} (π : Projection P Q) (e : ∀ p : P,
    Possible I R p ↔ Possible B R (π.proj p)) :
    has I R P = BooleanTest.pull π (has B R Q) := by
  apply Value.ext
  intro p
  exact ⟨fun a => fun q l => ⟨q,le_rfl,weaken l ((e p).mp (combine a))⟩,
    fun b => fun q l => ⟨q,le_rfl,weaken l ((e p).mpr (combine b))⟩⟩

theorem values {π : Projection P Q} (h : Calculus ν Δ π) : Values ν Δ π :=
  fun _ _ => ⟨hasValue π (fun p => (h _ _ p).1),hasValue π (fun p => (h _ _ p).2)⟩

theorem Calculus.compose {π : Projection D P} {σ : Projection P Q}
    (a : Relative π) (b : Calculus ν Δ σ) : Calculus ν Δ (joinProj π σ) :=
  fun α β x => ⟨(a α β x).1.trans (b _ _ _).1,(a α β x).2.trans (b _ _ _).2⟩

end Singular.Wide.Prepare
end
