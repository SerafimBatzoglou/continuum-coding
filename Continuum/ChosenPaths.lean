import Continuum.BranchLower

/-! # Cofinal branches on the selected coordinates of the product -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {L : I → Levels P θ ρ} {C : I → Value P} {b : I} {τ : Cardinal.{0}}

namespace Sprout
variable {a c d : Sprout L C} {U : Set (Sprout L C)}

def path (L : I → Levels P θ ρ) (C : I → Value P) (b : I) : Path (Sprout L C) ρ :=
  fun i => Value.close fun x => b ∈ x.support ∧ i < x.height ∧ (x.top b i).atCond x.first

theorem path_agree (m : b ∈ a.support) (v : (C b).atCond a.first) :
    Agree a a.height (path L C b) (project (prior L C) (a.top b)) := by
  intro i t c d
  constructor
  · intro u
    apply Value.regular
    intro y k
    obtain ⟨z,w,_,_,h⟩ := u y k
    have za := w.trans (k.trans d)
    have e := za.same b m _ le_rfl (Value.down _ za.first v)
    exact ⟨z,w,(e i t _ le_rfl).mpr h⟩
  intro u y k
  have ya := k.trans d
  have e := ya.same b m _ le_rfl (Value.down _ ya.first v)
  exact ⟨y,le_rfl,ya.sub m,t.trans_le ya.height,
    (e i t _ le_rfl).mp (Value.down _ k.first u)⟩

theorem cofinal (g : ∀ b, Tree (L b)) (reg : RegularHeight ρ) (inf : ℵ₀ ≤ θ)
    (v : (C b).atCond a.first) :
    CofinalPath (moveTree (prior L C) (L b)) a (path L C b) := by
  intro i
  apply Through.dense
  intro c d
  have sz : #({b} ∪ c.support : Set I) < θ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt inf (mk_lt_aleph0.trans_le inf) c.small)
  obtain ⟨z,w,_,e,m⟩ := grow g reg inf c (le_max_left c.height i) sz subset_union_right
  have sub : b ∈ z.support := m.symm ▸ mem_union_left _ (mem_singleton b)
  have lt := (le_max_right _ _).trans_eq e.symm
  have t := ((g b).same z.first _ _ lt _ le_rfl _).mpr ((z.valid b sub).cut lt)
  exact ⟨z,w,(through_iff.mpr t).change ((path_agree sub
    (Value.down _ (w.trans d).first v)).symm.cut lt)⟩

def selected (g : ∀ b, Tree (L b)) (reg : RegularHeight ρ) (inf : ℵ₀ ≤ θ)
    (v : (C b).atCond a.first) (E : Node θ ρ ↪ Index ρ) :
    Branch (bits E (moveTree (prior L C) (L b))) a :=
  (cofinal g reg inf v).branch E

end Sprout
end Continuum.Preparation.Batch.Grove
end
