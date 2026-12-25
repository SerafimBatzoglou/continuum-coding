import Continuum.RaisedRequests

/-! # Reading the upper tree from its table addresses -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

theorem upper_slots (cap : CollectsAt (width m) P)
    (d : C.Ref (fun _ => top m)) {T : Γ → Tab m} (t : Tables.Named le_rfl C T)
    {j : Γ → Index m} {w : C.Term (fun γ => idx (j γ))} {U : Γ → Tower.Tree m}
    (u : Trees.Named le_rfl C U) (hd : v d.slot = ground P (Batch.height m).ord)
    {J : NodeAt (m+1)} (a : ∀ p, Computes w v (pointAt P J) p) :
    SmallName.cert (width m) v (Tower.Syntax.upper d t j w u).formula =
      requested (treeTrace u v) (fun k x y => Batch.readValue (tableTrace t v)
        (Batch.predicate m (J,k,x,y))) := by
  let D := Codec.domain le_rfl d
  let X := (C.last point).up point
  let Y := (C.bind point).last point
  let W := (C.bind point).bind point
  let u' := (u.up point).up point
  let t' := (t.up point).up point
  let d' := (d.up point).up point
  unfold Tower.Syntax.upper requested
  erw [three_all (C := C) (v := v)]
  apply iInf_congr
  intro k
  erw [twice cap D _ (height_le m) (v := v) hd]
  apply iInf_congr
  intro x
  apply iInf_congr
  intro y
  let V' := add (add v (pointAt P x)) (pointAt P y)
  have b (p : P) := upper_value (C := W) d' (j := fun z => j z.1.1)
    (x := fun z => z.1.2) (y := Prod.snd) hd
    (((a p).up point (pointAt P x)).up point (pointAt P y)) k
    (at_point (C := W) (v := V') le_rfl (fun z => z.1.2) X (j := x) rfl p)
    (at_point (C := W) (v := V') le_rfl Prod.snd Y (j := y) rfl p)
  have r := read_value (C := W) le_rfl cap t' d'
    (fun z => predicate m (j z.1.1,k,z.1.2,z.2)) _
    (fun z => (U z.1.1).bit k z.1.2 z.2) (u'.bit d' k (fun z => z.1.2) Prod.snd X Y)
    (v := V') hd (j := Batch.predicate m (J,k,x,y)) b
  rw [bit_value (v := V') u' d' k _ _ X Y hd (u := x) (w := y) rfl rfl] at r
  exact r
end Continuum.FiniteHeight.Raised
end
