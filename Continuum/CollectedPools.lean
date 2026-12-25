import Continuum.OrdinalBranches
import Continuum.RootRows

/-! # Simultaneous bounds on compatible earlier supports and indices -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

structure Pools (P : Type) [Preorder P] (θ τ ρ : Cardinal.{0}) : Prop where
  reg : θ.IsRegular
  le : θ ≤ τ
  succ : ρ = Order.succ τ
  collect : CollectsAt τ P
  bounded : Grove.Bounded θ P
  roots : ∀ {V : Type} (u : Set V), #u ≤ τ → #(Delta.Roots θ u) ≤ τ

namespace Pools

theorem inf (a : Pools P θ τ ρ) : ℵ₀ ≤ τ := a.reg.aleph0_le.trans a.le

theorem gap (a : Pools P θ τ ρ) : τ < ρ := (Order.lt_succ _).trans_eq a.succ.symm

theorem high (a : Pools P θ τ ρ) : RegularHeight ρ := by
  have h := a.succ
  rw [h]
  exact ⟨isRegular_succ a.inf,a.inf.trans_lt (Order.lt_succ _)⟩

theorem reduce (a : Pools P θ τ ρ) (l : #I < ρ) : #I ≤ τ :=
  Order.lt_succ_iff.mp (l.trans_eq a.succ)

theorem capture (a : Pools P θ τ ρ) (size : #I ≤ τ) (U : I → Set P)
    (anti : ∀ i, ∀ p ∈ U i, ∀ q ∈ U i, Compatible p q → p = q)
    (sets : ∀ i, ↥(U i) → Set V) (small : ∀ i j, #(sets i j) ≤ τ)
    (ord : ∀ i, ↥(U i) → Index ρ) (p : P) :
    ∃ q ≤ p, ∃ b, ∃ S : Set V, #S ≤ τ ∧
      ∀ i (j : U i), Compatible j.val q → ord i j < b ∧ sets i j ⊆ S := by
  obtain ⟨q,l,T,sub,sz,g⟩ := a.collect.select a.inf size
    (fun i => {z | ∃ w ∈ U i, z ≤ w}) p
  let J := Σ i, ↥(T i)
  choose w m y using fun j : J => sub j.1 j.2.property
  let v (j : J) : U j.1 := ⟨w j,m j⟩
  obtain ⟨b,h⟩ := a.high.strict_bound (sz.trans_lt a.gap) (fun j => ord j.1 (v j))
  have bound := Delta.union_bound a.inf sz (f := fun j => sets j.1 (v j))
    (fun _ => small _ _)
  refine ⟨q,l,b,_,bound,?_⟩
  rintro i j ⟨r,d,e⟩
  obtain ⟨t,z,x,f,k⟩ := g i r e ⟨_,j.property,d⟩
  let o : J := ⟨i,t,z⟩
  have eq : j = v o := Subtype.ext (anti i _ j.property _ (m o) ⟨x,f.trans d,k.trans (y o)⟩)
  rw [eq]
  exact ⟨h o,subset_iUnion (fun j : J => sets j.1 (v j)) o⟩

end Pools

end Continuum.Preparation.Batch
end
