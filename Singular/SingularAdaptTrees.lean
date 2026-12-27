import SingularAdaptProducts
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Grove (Resources)
local notation "Trees" => Grove.Stage
variable {a c : Trees P θ ρ J} {b : J}

def atKey (u : b ∈ a.support) : Trees P θ ρ J where
  first := a.first
  height := a.height
  support := {b}
  small := (mk_le_mk_of_subset (singleton_subset_iff.mpr u)).trans_lt a.small
  top := a.top
  good j v := by obtain rfl := mem_singleton_iff.mp v; exact a.good _ u

theorem compatibleKey (u : b ∈ a.support) (v : b ∈ c.support)
    (d : a ≤ c ∨ c ≤ a) (e : a.height ≤ c.height) (l : p ≤ a.first) (k : p ≤ c.first) :
    (atKey v).move p k ≤ atKey u := by
  refine ⟨l,e,Set.Subset.rfl,?_⟩
  intro j m
  obtain rfl := mem_singleton_iff.mp (show j ∈ ({b} : Set J) from m)
  rcases d with d|d
  · have g := ((d.same j v).down l).symm
    exact g.cut e
  exact (d.same j u).down k

theorem treesClosed (reg : RegularHeight ρ) (s : Resources P θ ρ) :
    (Grove.Stage.prior P θ ρ J).ClosedOver ρ := by
  intro i f anti p l
  have t := Continuum.Index.small i
  obtain ⟨h,lt⟩ := reg.strict_bound t (fun j => (f j).height)
  let S (b : J) := {x | ∃ j, ∃ u : b ∈ (f j).support, x = atKey u}
  have coh (b : J) : Grove.Stage.Coherent (S b) := by
    rintro _ ⟨j,u,rfl⟩ _ ⟨k,v,rfl⟩ e q m n
    exact compatibleKey u v ((le_total k j).imp (fun v => anti v) (fun v => anti v)) e m n
  have bound (b : J) : ∀ x ∈ S b, x.height ≤ h := by
    rintro _ ⟨j,u,rfl⟩
    exact (lt j).le
  choose F ok fits using fun b => (coh b).common_level s (bound b) b p
  have sm : #(⋃ j, (f j).support) < ρ :=
    (card_iUnion_lt_iff_forall_of_isRegular reg.reg t).mpr (fun j => (f j).small)
  refine ⟨⟨p,h,_,sm,F,fun b _ => ok b⟩,le_rfl,fun j =>
    ⟨l j,(lt j).le,fun _ m => mem_iUnion.mpr ⟨j,m⟩,?_⟩⟩
  intro b m
  have u := fits b (atKey m) ⟨j,m,rfl⟩ (mem_singleton b) p le_rfl (l j)
  exact u.cut (le_min le_rfl (lt j).le)

end Singular.Signal.Adapt
end
