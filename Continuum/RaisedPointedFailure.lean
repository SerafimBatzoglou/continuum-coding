import Continuum.RaisedPointedValidValues

/-! # Reading the predecessor test and the natural-number quantifiers -/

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


theorem ext_value (k : C.Ref (fun _ => top m)) (r : C.Ref a)
    (hk : v k.slot = topSet P m) :
    truth (Pointed.failsExt k r).formula v = extFailure (linkValue m (v r.slot)) := by
  simp only [Pointed.failsExt,Context.Domain.ex,Context.Domain.all]
  erw [bex_top _ hk]
  apply iSup_congr
  intro i
  erw [bex_top _ (show add v (pointAt P i) (some k.slot) = topSet P m from hk)]
  apply iSup_congr
  intro j
  let w := add (add v (pointAt P i)) (pointAt P j)
  simp only [Context.Bounded.and,Context.Bounded.congr,Context.Bounded.neg,Context.Ref.eq,
    t_and,t_neg,t_eq]
  erw [ball_top _ (show w (some (some k.slot)) = topSet P m from hk)]
  refine congrArg₂ (· ⊓ ·) ?_ (iInf_congr fun u => ?_)
  · exact congrArg (fun x : Value P => xᶜ) (Compiled.slot_eq i j) |>.trans (Compiled.const_neg _)
  · erw [agree_value]
    simp only [Context.Ref.link,truth_link]
    rfl

theorem small_omega (P : Type) [Preorder P] [Nonempty P] (m : ℕ) :
    Packed (width m) (ground P Ordinal.omega0) :=
  Packed.ground_packed (infinite m) _ (Ordinal.card_omega0.le.trans (infinite m))

theorem pointed_omega (cap : CollectsAt (width m) P) (v : C.Slot → Obj P) (p : P) :
    Computes (Pointed.omega C) v (ground P Ordinal.omega0) p := by
  refine ⟨small_omega P m,fun z q _ => ?_⟩
  change (cert _ _ (.fromBounded (Language.Matrix.omega none))).atCond _ ↔ _
  rw [cert_fromBounded _ (infinite m),Batch.wider_omega _ _ (infinite m) z.property]
  rfl

theorem each_nat (cap : CollectsAt (width m) P) {u : α → Obj P} {b : α}
    (f : Existential (Option α)) (h : u b = ground P Ordinal.omega0) :
    cert (width m) u (.all b f) = ⨅ n : ℕ, cert (width m) (add u (ground P n)) f := by
  obtain ⟨g,s,t⟩ := (Compiled.naturals P).onto
  have e : Packed (width m) (u b) := h.symm ▸ small_omega P m
  rw [cert_all_family_at _ (infinite _) cap _ _ _ (h.trans (ground_eq ..)) e,← s.iInf_comp]
  simp only [t]

end Continuum.FiniteHeight.Raised
end
