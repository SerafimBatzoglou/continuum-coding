import Continuum.RaisedPointedCodes

/-! # The transitive-isomorphism branch of the pointed decoder -/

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


def respects (m : ℕ) (r z f : Obj P) :=
  ⨅ i : NodeAt m, ⨅ j : NodeAt m, agree (linkValue m r i j)
    (imageLt z f (pointAt P i) (pointAt P j))

def collapseValue (m : ℕ) (r x : Obj P) :=
  ⨆ z : Candidates (width m) P, ⨆ f : Candidates (width m) P,
    transitive z.val ⊓ (bij (topSet P m) z.val f.val ⊓ (x ∈ᴮ z.val ⊓
    (bSet.pair (pointAt P (origin m)) x ∈ᴮ f.val ⊓ respects m r z.val f.val)))

theorem keeps_edges (k : C.Ref (fun _ => top m)) (r : C.Ref a)
    (f : C.Ref b) (Z : C.Ref d) (hk : v k.slot = topSet P m) :
    let i := (C.last point).up point
    let j := (C.bind point).last point
    let check := (Pointed.domain k).all (((Pointed.domain k).up point).all
      ((((r.up point).up point).link i j).iff
      (((f.up point).up point).imageLt ((Z.up point).up point) i j)))
    truth check.formula v = respects m (v r.slot) (v Z.slot) (v f.slot) := by
  intro i j check
  simp only [check,Context.Domain.all]
  erw [ball_top _ hk]
  apply iInf_congr
  intro u
  erw [ball_top _ (show add v (pointAt P u) (some k.slot) = topSet P m from hk)]
  apply iInf_congr
  intro w
  rw [agree_value,image_value,Context.Ref.link,truth_link]
  rfl

theorem root_link (f : C.Ref a) (X : C.Ref b) :
    let root := fun _ : Γ => point (Pointed.origin m)
    cert (width m) v ((Pointed.zero C).use
      (((f.keep root).link (C.known root) (X.keep root)).code)).formula =
      bSet.pair (pointAt P (origin m)) (v X.slot) ∈ᴮ v f.slot := by
  intro root
  apply Value.ext
  intro p
  rw [(pointed_zero v p).use,Context.Bounded.code,cert_fromBounded _ (infinite _),
    Context.Ref.link,truth_link]
  rfl

theorem valid_value (k : C.Ref (fun _ => top m)) (r : C.Ref a) (X : C.Ref b)
    (hk : v k.slot = topSet P m) :
    cert (width m) v (Pointed.validCode k r X).formula = collapseValue m (v r.slot) (v X.slot) := by
  simp only [Pointed.validCode,Context.any,Context.Code.and,cert_ex _ (infinite _),
    cert_and _ (infinite _)]
  apply iSup_congr
  intro z
  apply iSup_congr
  intro f
  let w := add (add v z.val) f.val
  let t := (k.up id).up id
  let Z := (C.last id).up id
  let F := (C.bind id).last id
  let L := (r.up id).up id
  have e : w t.slot = topSet P m := hk
  have g := keeps_edges (v := w) t L F Z e
  erw [root_link (v := w) F ((X.up id).up id)]
  simp only [Context.Bounded.code,cert_fromBounded _ (infinite _),Pointed.trans,
    truth_trans,Context.Ref.inside,t_mem]
  erw [g,bij_value]
  rw [← hk]
  rfl

end Continuum.FiniteHeight.Raised
end
