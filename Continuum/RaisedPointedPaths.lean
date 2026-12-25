import Continuum.RaisedPointedFailure

/-! # Descending paths with arbitrary Boolean-valued choices -/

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


def pathAt (m : ℕ) (f : Obj P) (n : ℕ) (i : NodeAt m) :=
  bSet.pair (ground P n) (pointAt P i) ∈ᴮ f

theorem next_use (i : C.Ref a) (n : ℕ) (e : v i.slot = ground P n)
    (h : ∀ γ z, mem z (b γ) ↔ z = a γ ∨ mem z (a γ))
    {l : Γ → Prop} (u : (C.given b).Code l) :
    cert (width m) v ((i.term.successor h).use u).formula =
      cert (width m) (add v (ground P (↑(n+1 : ℕ)))) u.formula := by
  apply Value.ext
  intro p
  have t : Computes i.term v (ground P n) p := by
    rw [← e]
    exact ref_value i (e.symm ▸ small_nat P n) p
  have j : ((n+1 : ℕ) : Ordinal.{0}) = Order.succ (n : Ordinal.{0}) := by
    rw [Nat.cast_add_one,Order.succ_eq_add_one]
  rw [j]
  exact (t.successor (by rw [← j]; exact cardNat _) h).use u

theorem path_value (cap : CollectsAt (width m) P) (k : C.Ref (fun _ => top m))
    (o : C.Ref (fun _ => zeroHeight m)) (r : C.Ref a) (f : C.Ref b)
    (hk : v k.slot = topSet P m) (ho : v o.slot = ground P Ordinal.omega0) :
    cert (width m) v (Pointed.pathCode k o r f).formula =
      downSequence (linkValue m (v r.slot)) (pathAt m (v f.slot)) := by
  simp only [Pointed.pathCode,Context.Code.and,cert_and _ (infinite _),Context.Domain.each]
  refine congrArg₂ (· ⊓ ·) ?_ ?_
  · simp only [Context.Bounded.code,cert_fromBounded _ (infinite m),
      Context.Domain.all,Context.Domain.ex]
    erw [Compiled.ball (Compiled.naturals P) v _ _ ho]
    apply iInf_congr
    intro n
    erw [bex_top _ (show add v (ground P n) (some k.slot) = topSet P m from hk)]
    apply iSup_congr
    intro i
    erw [Context.Ref.link,truth_link]
    rfl
  · erw [each_nat cap _ ho]
    apply iInf_congr
    intro n
    let w := add v (ground P n)
    erw [next_use (C.last nat) n (v := w) rfl]
    simp only [Context.Bounded.code,cert_fromBounded _ (infinite m),Context.Domain.all]
    let u := add w (ground P (↑(n+1 : ℕ)))
    erw [ball_top _ (show u (some (some k.slot)) = topSet P m from hk)]
    apply iInf_congr
    intro i
    erw [ball_top _ (show add u (pointAt P i) (some (some (some k.slot))) = topSet P m from hk)]
    apply iInf_congr
    intro j
    simp only [Context.Bounded.imp,truth_imp,Context.Ref.link,truth_link]
    rfl



theorem path_onto (g : ℕ → NodeAt m → Value P) :
    ∃ f : Candidates (width m) P, pathAt m f.val = g := by
  let D := (Coordinates.nat P).prod (points P m)
  have sz : #(ℕ × NodeAt m) ≤ width m := by
    simp only [mk_prod,Cardinal.mk_nat,mk_ord_toType,lift_id]
    exact (mul_le_mul' (infinite m) (height_le m)).trans (mul_eq_self (infinite m)).le
  have sm : ∀ j, Packed (width m) (D.point j) :=
    fun j => Packed.pair (infinite m) (small_nat P j.1) (packed_point (height_le m) j.2)
  refine ⟨⟨_,D.packed_write (infinite m) sz sm (Function.uncurry g)⟩,?_⟩
  funext x y
  exact congrFun (D.trace_write (Function.uncurry g)) (x,y)

theorem bad_value (cap : CollectsAt (width m) P) (k : C.Ref (fun _ => top m))
    (r : C.Ref a) (hk : v k.slot = topSet P m) :
    cert (width m) v (Pointed.badCode k r).formula = defect (linkValue m (v r.slot)) := by
  simp only [Pointed.badCode,Context.Code.or,Context.Code.congr,cert_or]
  refine congrArg₂ (· ⊔ ·) ?_ ?_
  · rw [Context.Bounded.code,cert_fromBounded _ (infinite _),ext_value k r hk]
  · let H := fun f : Candidates (width m) P => pathAt m f.val
    have surj : Function.Surjective H := path_onto
    rw [← surj.iSup_comp]
    apply Value.ext
    intro p
    rw [(pointed_omega cap v p).use,Context.any,cert_ex _ (infinite _)]
    suffices (⨆ f : Candidates (width m) P, cert (width m) (add (add v (ground P Ordinal.omega0)) f.val)
        (Pointed.pathCode ((k.keep (fun _ => zeroHeight m)).up id)
          ((C.known (fun _ => zeroHeight m)).up id) ((r.keep (fun _ => zeroHeight m)).up id)
          ((C.given (fun _ => zeroHeight m)).last id)).formula) =
            ⨆ f, downSequence (linkValue m (v r.slot)) (H f) by rw [this]
    apply iSup_congr
    intro f
    exact path_value cap _ _ _ _ hk rfl

end Continuum.FiniteHeight.Raised
end
