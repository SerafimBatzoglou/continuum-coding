import Continuum.RaisedPointedPaths

/-! # Local alternatives for every name satisfying the pointed formula -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Batch (width height_le infinite height_infinite)
open Values (pointAt at_rank image_value bij_value extFailure downSequence defect Presents RealizesRelation Separated edges)
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)


variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}


theorem empty_value (X : C.Ref a) (v : C.Slot → Obj P) :
    cert (width m) v (Pointed.isEmpty X).formula = v X.slot =ᴮ Template.Boolean.z P := by
  simp only [Pointed.isEmpty,Context.Code.congr,Context.Bounded.code,cert_fromBounded _ (infinite m)]
  exact Template.Boolean.empty_truth v X.slot

def writesPairs (m : ℕ) (r s : Obj P) :=
  ⨅ i : NodeAt m, ⨅ j, reads (linkValue m r i j) (lit (pairAt s i j))

theorem decoder_general (cap : CollectsAt (width m) P) (k : C.Ref (fun _ => top m))
    (s : C.Ref a) (x : C.Ref b) (hk : v k.slot = topSet P m) :
    cert (width m) v (Pointed.decoder k s x).formula = ⨆ r : Candidates (width m) P,
      writesPairs m r.val (v s.slot) ⊓ (collapseValue m r.val (v x.slot) ⊔
        (defect (linkValue m r.val) ⊓ v x.slot =ᴮ Template.Boolean.z P)) := by
  simp only [Pointed.decoder,Context.Code.congr,
    Context.any,cert_ex _ (infinite _),Context.Code.and,cert_and _ (infinite _),
    Context.Code.or,cert_or]
  apply iSup_congr
  intro r
  have e : add v r.val (k.up id).slot = topSet P m := hk
  erw [named_value cap _ _ _ e,valid_value _ _ _ e,bad_value cap _ _ e,empty_value]
  rfl

theorem decoder_value (cap : CollectsAt (width m) P) (s x : Obj P) :
    rowCert m (Pointed.formula m) s x = ⨆ r : Candidates (width m) P,
      writesPairs m r.val s ⊓ (collapseValue m r.val x ⊔
        (defect (linkValue m r.val) ⊓ x =ᴮ Template.Boolean.z P)) :=
  decoder_general (C := Pointed.inputs m) (a := Prod.fst) (b := Prod.snd)
    (v := entry (topSet P m) s x) cap ⟨.k,fun _ => rfl⟩ ⟨.b,fun _ => rfl⟩
      ⟨.x,fun _ => rfl⟩ rfl

theorem writes_iff :
    (writesPairs m r s).atCond p ↔ Values.Presents p (linkValue m r) (pairAt s) := by
  simp only [writesPairs,all_at,reads_iff,Values.Presents]



end Continuum.FiniteHeight.Raised
end
