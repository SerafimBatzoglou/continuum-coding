import SingularPrepared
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

variable {κ : Cardinal.{0}}

def Composite [Nonempty (Base P)] [Nonempty D]
    (π : Projection D (Base (Cond P ν Δ))) (j : ℕ) (κ : Cardinal.{0}) :=
  let σ := joinProj π (descend (proj P ν Δ))
  Level D j ν ∧ Tail ν Δ (Order.succ κ) σ ∧ Throughout σ j ν κ

theorem composite [Nonempty P] [Nonempty (Base P)] [Nonempty D]
    (π : Projection D (Base (Cond P ν Δ))) (onto : Function.Surjective π.proj)
    (rel : Relative π) (h : ∀ p : P, Rungs p j ν) (lt : ν ≤ Δ)
    (s : #(Cond P ν Δ) ≤ Δ) (b : #D ≤ Order.succ κ)
    (z : Fol.all_forced_in ⊤ (_root_.V (Value D)) ZFC)
    (f : First.Final D κ) (pow : Param.Plateau κ D) : Composite π j κ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  have i := (h p).info.1
  have reg := regularIn (fun t : P => (h t).info.2)
  have afterPrep (c : Cond P ν Δ) := (h c.base).after (c := c) le_rfl reg
  have lv : Level D j ν := level fun t => rungsUp (x := t) rel (rungsBase afterPrep _)
  have raw : Calculus ν Δ (descend (proj P ν Δ)) :=
    fun α β c => ⟨descExact i lt reg s c α,descExact i lt reg s c α⟩
  exact ⟨lv,tailOf b ((descSurj (covers i)).comp onto) (Calculus.compose rel raw),
    throughoutOf _ z f lv pow⟩

def FinalStage (P : Type) [Preorder P] [Nonempty P] (j : ℕ) (ν Δ κ : Cardinal.{0})
    (s : κ.IsSingular) :=
  let C := Cond P ν Δ
  ∃ _bp : Nonempty (Base P), ∃ _bc : Nonempty (Base C),
    ∃ T : SingularProduct.Moving.Table κ, Sound T ∧ Chosen s T ∧
    ∃ S : Scale κ, #(Base C) < S.width 0 ∧
    ∃ w : Wiring κ (Base C) (Columns κ), Factor S T (separated C) w ∧
      BooleanOrders.Witness S T w ∧ First.Final (Stage S T w) κ ∧
      ∃ _ne : Nonempty (Stage S T w), Composite (startProjection (separated C) S T w) j κ

theorem closeUp [Nonempty P] (h : ∀ p : P, Rungs p j ν) (lt : ν ≤ Δ)
    (s : #(Cond P ν Δ) ≤ Δ) (sing : κ.IsSingular) [Nonempty (Cond P ν Δ)]
    (o : First.Over κ sing (Cond P ν Δ)) : FinalStage P j ν Δ κ sing := by
  obtain ⟨T,g,b,_,_,_,n,S,k,w,t,r,f⟩ := o
  have bp : Nonempty (Base P) := Nonempty.map (baseProjection P).proj inferInstance
  have ne := r.ready.order.present
  refine ⟨bp,n,T,g,b,S,k,w,t,r,f,ne,?_⟩
  obtain ⟨a,_,e⟩ := t
  exact composite _ (a.onto _) e.relative h lt s a.size (a.zfc ne) f (r.ready.powers ne)

end Singular.Wide.Prepare
end
