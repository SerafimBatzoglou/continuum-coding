import Continuum.RegionSides

/-! # Passing actual tree names from a restricted product to the whole product -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation
open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Proper bits proper)
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {p q : P} {a : Value P} {Z W : FiniteHeight.Tower.Eval.Bits 1 P}

open FiniteHeight.Tower.Full (valid valid_iff)
variable {R : Type} [Preorder R] {π : Projection R P}

theorem validity_map (F : Map P R) (Z : FiniteHeight.Tower.Eval.Bits 1 P) :
    F (valid Z) = valid (fun k x y => F (Z k x y)) := by
  simp only [valid,Iteration.Final.reads,map_iInf,map_iSup,map_inf,map_sup,map_compl',
    const_map,lit_map]

theorem sub_join {x : R} (h : a.atCond (π.proj x)) {I : Type} (f : I → Value (Region π a)) :
    (⨆ i, unrestricted (f i)).atCond x ↔ (⨆ i, f i).atCond ⟨x,h⟩ := by
  change (pull (forgetRegion π a) (⨆ i, unrestricted (f i))).atCond ⟨x,h⟩ ↔ _
  rw [pull_join]
  simp only [unrestricted_eq]

def from_region (N : TreeInput (Region π a)) : TreeOn (pull π a) where
  Z k x y := unrestricted (N.Z k x y)
  proper r h := by
    let F := alongMap (forgetRegion π a)
    apply (valid_iff _).mp
    change (F (valid (fun k x y => unrestricted (N.Z k x y)))).atCond ⟨r,h⟩
    rw [validity_map]
    have e (f : Value (Region π a)) : F (unrestricted f) = f := unrestricted_eq _
    simp only [e]
    exact (valid_iff _).mpr (N.proper ⟨r,h⟩)
  above r h i j x lt t := by
    have d := N.above ⟨r,h⟩ i j x lt ((unrestricted_iff _ ⟨r,h⟩).mp t)
    apply (some_at ..).mpr
    intro q l
    let u : Region π a := ⟨q,a.down (π.mono l) h⟩
    obtain ⟨v,k,y,z,w⟩ := (some_at ..).mp d u l
    exact ⟨v.val,k,y,(unrestricted_iff _ v).mpr z,(unrestricted_iff _ v).mpr w⟩
  count i hi r h := by
    obtain ⟨v,l,e,b⟩ := N.count i hi ⟨r,h⟩
    refine ⟨v.val,l,fun n x => unrestricted (e n x),
      fun n => (sub_join v.property (e n)).mpr (b.total n),?_,?_,?_⟩
    · intro q k n x g
      let u : Region π a := ⟨q,a.down (π.mono k) v.property⟩
      exact (unrestricted_iff _ u).mpr (b.valid u k n x ((unrestricted_iff _ u).mp g))
    · intro q k n m x y g t
      let u : Region π a := ⟨q,a.down (π.mono k) v.property⟩
      exact b.bij u k n m x y ((unrestricted_iff _ u).mp g) ((unrestricted_iff _ u).mp t)
    · intro q k x g
      let u : Region π a := ⟨q,a.down (π.mono k) v.property⟩
      exact (sub_join u.property (fun n => e n x)).mpr (b.covers u k x ((unrestricted_iff _ u).mp g))

theorem inputs_agree (N : TreeInput (Region π a)) (k : Fin 3) (x y : Label) :
    pull (forgetRegion π a) ((from_region N).input.Z k x y) = N.Z k x y := by
  apply Value.ext
  intro r
  exact (((from_region N).active (p := r.val) r.property k x y r.val le_rfl).symm.trans
    (unrestricted_iff (N.Z k x y) r))

end Continuum.Iteration.Prescribe
end
