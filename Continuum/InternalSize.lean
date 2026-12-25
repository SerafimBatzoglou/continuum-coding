import Continuum.BooleanDomain
import Flypitch4.Zfc

/-! # The internal hereditary-size test with an ordinal bound -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

namespace Internal

def transitive (z : Obj P) : Value P :=
  ⨅ x : Obj P, ⨅ y : Obj P, (x ∈ᴮ z ⊓ y ∈ᴮ x) ⟹ y ∈ᴮ z

def total (z f k : Obj P) : Value P :=
  ⨅ x : Obj P, x ∈ᴮ z ⟹ ⨆ i : Obj P, i ∈ᴮ k ⊓ bSet.pair x i ∈ᴮ f

def distinct (x y z f i : Obj P) : Value P :=
  (x ∈ᴮ z ⊓ (y ∈ᴮ z ⊓ (bSet.pair x i ∈ᴮ f ⊓ bSet.pair y i ∈ᴮ f))) ⟹ x =ᴮ y

def functional (z f k : Obj P) : Value P :=
  ⨅ x : Obj P, ⨅ y : Obj P, ⨅ i : Obj P, i ∈ᴮ k ⟹ distinct x y z f i

def small (x k : Obj P) : Value P :=
  ⨆ z : Obj P, ⨆ f : Obj P, x ∈ᴮ z ⊓ (transitive z ⊓ (total z f k ⊓ functional z f k))

theorem total_slots (z f : Obj P) (κ : Cardinal.{0}) :
    total z f (ground P κ.ord) =
      ⨅ x : Obj P, x ∈ᴮ z ⟹ ⨆ i : Index κ, bSet.pair x (slot P i) ∈ᴮ f := by
  rw [total,slots]
  apply iInf_congr
  intro x
  rw [← bounded_exists (h_congr := B_ext_pair_mem_right)]
  simp only [family,bSet.bval,bSet.func,top_inf_eq]
  rfl

theorem functional_slots (z f : Obj P) (κ : Cardinal.{0}) :
    functional z f (ground P κ.ord) =
      ⨅ x : Obj P, ⨅ y : Obj P, ⨅ i : Index κ, distinct x y z f (slot P i) := by
  rw [functional,slots]
  apply iInf_congr
  intro x
  apply iInf_congr
  intro y
  have ext : B_ext (distinct x y z f) :=
    B_ext_imp (h₁ := B_ext_inf B_ext_const (B_ext_inf B_ext_const
      (B_ext_inf B_ext_pair_mem_right B_ext_pair_mem_right))) (h₂ := B_ext_const)
  rw [← bounded_forall (h_congr := ext)]
  simp only [family,bSet.bval,bSet.func,imp,compl_top,bot_sup_eq]
  rfl

theorem cover_iff (z f : Obj P) (κ : Cardinal.{0}) (p : P) :
    (total z f (ground P κ.ord) ⊓ functional z f (ground P κ.ord)).atCond p ↔
      CoveredAt κ z f p := by
  rw [total_slots,functional_slots]
  simp only [distinct,all_at,some_at,imp,imp_at,inf_at,and_imp,CoveredAt]

theorem transitive_iff (z : Obj P) (p : P) :
    (transitive z).atCond p ↔ TransitiveAt z p := by
  simp only [transitive,all_at,imp,imp_at,inf_at,and_imp,TransitiveAt]

theorem small_iff (x : Obj P) (κ : Cardinal.{0}) (p : P) :
    (small x (ground P κ.ord)).atCond p ↔ HereditaryAt κ x p := by
  simp only [small,some_at]
  constructor
  · intro h q qp
    obtain ⟨r,rq,z,hz⟩ := h q qp
    obtain ⟨s,sr,f,hf⟩ := hz r le_rfl
    exact ⟨s,sr.trans rq,z,f,hf.1,(transitive_iff z s).mp hf.2.1,(cover_iff z f κ s).mp hf.2.2⟩
  · intro h q qp
    obtain ⟨r,rq,z,f,hz,ht,hf⟩ := h q qp
    refine ⟨r,rq,z,?_⟩
    intro s sr
    refine ⟨s,le_rfl,f,(x ∈ᴮ z).down sr hz,
      (transitive z).down sr ((transitive_iff z r).mpr ht),?_⟩
    exact Value.down _ sr ((cover_iff z f κ r).mpr hf)

theorem small_eq (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (x : Obj P) :
    small x (ground P κ.ord) = x ∈ᴮ domain κ P := by
  apply Value.ext
  intro p
  exact (small_iff x κ p).trans (domain_characterization inf cap x p).symm

end Internal

end Continuum.SmallName
end
