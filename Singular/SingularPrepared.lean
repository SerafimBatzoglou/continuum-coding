import SingularPrepareTail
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

open Fol
variable {κ : Cardinal.{0}}

def Prepared (P : Type) [Preorder P] [Nonempty P] (j : ℕ) (ν Δ κ : Cardinal.{0}) :=
  ∃ _ne : Nonempty (Cond P ν Δ),
    #(Cond P ν Δ) ≤ Δ ∧
    Fol.all_forced_in ⊤ (_root_.V (Value (Cond P ν Δ))) ZFC ∧
    Level P j ν ∧ Level (Cond P ν Δ) j ν ∧
    First.Initial (Cond P ν Δ) κ ∧
    Tail ν Δ Δ (proj P ν Δ) ∧
    (∀ c : Cond P ν Δ, ∀ β : Ordinal.{0}, 0 < β → β.card ≤ Δ → onto ν.ord β c)

theorem prepare [Nonempty P] (e : aleph δ = Δ)
    (h : ∀ p : P, Rungs p j ν) (lt : ν ≤ Δ) (s : #(Cond P ν Δ) ≤ Δ) :
    Prepared P j ν Δ (band δ) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  have i := (h p).info.1
  have reg := regularIn (fun t : P => (h t).info.2)
  have ne : Nonempty (Cond P ν Δ) := ⟨⟨p,Term.blank i⟩⟩
  refine ⟨ne,s,SmallName.models _,level h,level (fun c => (h c.base).after le_rfl reg),
    atBand e h s,tailOf s (covers i) ?_,fun c β a b => collapse i a b c⟩
  exact fun α β c => ⟨precise i lt reg s c α _,precise i lt reg s c α _⟩

def Throughout [Nonempty D] (π : Projection D P) (j : ℕ) (ν κ : Cardinal.{0}) :=
  (∀ f ∈ ZFC, finalTruth π f = ⊤) ∧ finalTruth π First.closed = ⊤ ∧
  throughout π (evalF (P := D) (DVec.cons (ground D ν.ord) DVec.nil) (levelF j 0)) = ⊤ ∧
  ∀ a : Cardinal.{0}, ℵ₀ ≤ a → a ≤ κ →
    let A := bSet.bv_powerset (ground D a.ord)
    let B := ground D (Order.succ κ).ord
    throughout π (Internal.compare A B) = ⊤ ∧ throughout π (Internal.compare B A) = ⊤

theorem throughoutOf [Nonempty D] (π : Projection D P)
    (z : Fol.all_forced_in ⊤ (_root_.V (Value D)) ZFC)
    (f : First.Final D κ) (l : Level D j ν) (pow : Param.Plateau κ D) :
    Throughout π j ν κ := by
  refine ⟨?_,(final_top π _).mpr (f inferInstance).2.2,(top_iff π _).mpr l,?_⟩
  · intro a m
    apply (final_top ..).mpr
    exact top_unique ((le_iInf_iff.mp (le_iInf_iff.mp z a)) m)
  intro a lo hi
  exact ⟨(top_iff π _).mpr (pow a lo hi).1,(top_iff π _).mpr (pow a lo hi).2⟩

end Singular.Wide.Prepare
end
