import SingularPrepareJoint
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

def Extension (P : Type) [Preorder P] [Nonempty P] (j : ℕ) (ν Δ : Cardinal.{0}) :=
  ∃ δ, aleph δ = Δ ∧ ν < Δ ∧
    (band δ).IsSingular ∧ (band δ).ord.cof = ℵ₀ ∧
    Prepared P j ν Δ (band δ) ∧
    FinalStage P j ν Δ (band δ) (First.bandSing δ)

theorem realize [Nonempty P] (L : SingularHeight.InL)
    (d : ∀ δ, Published (band δ)) (h : ∀ p : P, Rungs p j ν)
    (lt : ν < Δ) (s : #(Cond P ν Δ) ≤ Δ) : Extension P j ν Δ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  obtain ⟨δ,e⟩ := mem_range_aleph_iff.mpr ((h p).info.1.trans lt.le)
  have a := prepare e h lt.le s
  refine ⟨δ,e,lt,First.bandSing δ,First.bandCof δ,a,?_⟩
  obtain ⟨ne,_,_,_,_,f,_⟩ := a
  have sm := s.trans_lt (e.symm.trans_lt (First.baseLt δ))
  exact closeUp h lt.le s _ (First.initial L (First.bandSing δ) (First.bandCof δ)
    (d δ) sm f)

theorem setGeneric (L : SingularHeight.InL) (d : ∀ δ, Published (band δ))
    (P : Type) [Preorder P] [Nonempty P] (j : ℕ) :
    Fol.all_forced_in ⊤ (_root_.V (Value P)) ZFC ∧
    ∀ p : P, ∃ q ≤ p, ∃ ν, Rungs q j ν ∧
      ∃ _ne : Nonempty (Set.Iic q), ∀ μ : Cardinal.{0}, ν ≤ μ → #P ≤ μ →
        (Order.succ μ).IsRegular ∧ Extension (Set.Iic q) j ν (Order.succ μ) := by
  refine ⟨SmallName.models _,?_⟩
  intro p
  obtain ⟨q,k,ν,f⟩ := initial p j
  have n : Nonempty (Set.Iic q) := ⟨⟨q,le_rfl⟩⟩
  refine ⟨q,k,ν,f,n,?_⟩
  intro μ l m
  have g := powerGCH (f.info.1.trans l) (fun x _ => L x)
  have b : #(Set.Iic q) ≤ #P := mk_le_of_injective
    (Subtype.val_injective (p := fun t => t ∈ Set.Iic q))
  exact ⟨isRegular_succ (f.info.1.trans l),realize L d f.restrict
    (l.trans_lt (Order.lt_succ _)) (size f.info.1 l (b.trans m) g)⟩

theorem genericGrounds :
    (First.Holds K →
      (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = Order.succ K) ∧
      Ordering.Both (aleph0_le_aleph Ordinal.omega0)) ∧
    (SingularHeight.InL → (∀ δ, Published (band δ)) →
    ∀ P : Type, ∀ _ord : Preorder P, ∀ _ne : Nonempty P, ∀ j : ℕ,
      Fol.all_forced_in ⊤ (_root_.V (Value P)) ZFC ∧
      ∀ p : P, ∃ q ≤ p, ∃ ν, Rungs q j ν ∧
        ∃ _local : Nonempty (Set.Iic q), ∀ μ : Cardinal.{0}, ν ≤ μ → #P ≤ μ →
          (Order.succ μ).IsRegular ∧ Extension (Set.Iic q) j ν (Order.succ μ)) :=
  ⟨First.fixed.1,fun L d P _ _ => setGeneric L d P⟩

end Singular.Wide.Prepare
end
