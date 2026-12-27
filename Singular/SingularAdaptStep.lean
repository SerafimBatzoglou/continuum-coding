import SingularAdaptTrees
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

local notation "height" => Continuum.Preparation.Batch.height
open Iteration.Final (Same)

theorem overStep {i : ℕ} (s : StageData P i) :
    (Step.prior s).ClosedOver (height (i+1)) := by
  classical
  intro a f anti p l
  let G := ⋃ j, (f j).data.graph
  have sm : #G < height (i+1) :=
    (card_iUnion_lt_iff_forall_of_isRegular (height_reg i).reg
      (Continuum.Index.small a)).mpr fun j => (f j).data.small
  let D := Prod.fst '' G
  have chooseAt (k : D) : ∃ t, (k.val,t) ∈ G := by
    obtain ⟨⟨w,t⟩,m,b⟩ := k.property
    exact ⟨t,by rw [← b];exact m⟩
  choose val ok using chooseAt
  let g (k : D) := (k.val,val k)
  have small : #(Set.range g) < height (i+1) :=
    (mk_range_le).trans_lt ((mk_image_le).trans_lt sm)
  have single {k x y} (m : (k,x) ∈ Set.range g) (n : (k,y) ∈ Set.range g) : x = y := by
    obtain ⟨u,h⟩ := m
    obtain ⟨v,l⟩ := n
    have eq : u = v := Subtype.ext ((Prod.mk.inj h).1.trans (Prod.mk.inj l).1.symm)
    rw [eq] at h
    exact (Prod.mk.inj (h.symm.trans l)).2
  refine ⟨⟨p,⟨Set.range g,small,fun m n => single m n⟩⟩,le_rfl,?_⟩
  intro j
  refine ⟨l j,?_⟩
  intro k t m
  let u : D := ⟨k,⟨(k,t),mem_iUnion.mpr ⟨j,m⟩,rfl⟩⟩
  obtain ⟨b,h⟩ := mem_iUnion.mp (ok u)
  obtain ⟨z,d,e⟩ := anti.directed_ge b j
  obtain ⟨w,m₁,t₁⟩ := d.2 _ _ h
  obtain ⟨v,m₂,t₂⟩ := e.2 _ _ m
  obtain rfl := (f z).data.single m₁ m₂
  exact ⟨val u,⟨u,rfl⟩,fun j q g =>
    (t₁ j q (g.trans (l z))).symm.trans (t₂ j q (g.trans (l z)))⟩

abbrev Start := Batch.Step Preparation.Batch.start

theorem startClosed : ShortClosed ℵ₁ Start := by
  rw [← Arrays.first_card]
  exact (overStep Preparation.Batch.start).closed (fun _ _ _ => ⟨(),fun _ => le_rfl⟩)

end Singular.Signal.Adapt
end
