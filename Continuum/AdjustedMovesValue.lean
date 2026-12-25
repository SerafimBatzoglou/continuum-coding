import Continuum.AdjustedChecks

/-! # The two moves of the omission game on the adjusted domain -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Adjusted.Compiled
open Cardinal Value Language bSet SmallName SmallName.Internal
open Language.Matrix (add)
open Preparation.Batch (width height infinite height_le)
open Preparation.Batch.Arrays (Domain edgesAt)
open SmallName.Compiled (t_mem t_eq t_neg t_and nat_eq slot_eq slot_mem const_neg const_and
  liftH liftH_mem liftH_ord ground_matrix base pres data testRow present omitAt shape c d)
open BooleanTest.Game (pick_at left_at right_at)
open Game

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}
open Hereditary
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}
open BooleanTest BooleanTest.Eval Addresses
variable {s t f g w r z : Γ → H} (o : C.Ref (fun _ => O))
    (M' : C.Ref (fun _ => M)) (K' : C.Ref (fun _ => K))
    (T : C.Ref t) (S : C.Ref s) {δ : Γ → Mu} (D : C.Ref (fun γ => m (δ γ)))
    (R : C.Ref r) (W : C.Ref w) (F : C.Ref f) (A : C.Ref g) (Z : C.Ref z)
    (v : C.Slot → Obj P)

theorem step_value (cap : CollectsAt (width 2) P) (ho : v o.slot = ground P Ordinal.omega0)
    (hk : v K'.slot = ground P (height 2).ord) :
    val v (Block.step o K' T W F A).formula =
      Adjusted.Game.step (word (v T.slot)) (v W.slot) (v F.slot) (v A.slot) := by
  let I := C.last nat
  let U := (C.bind nat).last k
  let D := (C.bind nat).bind k
  let G := (D.last id).up id
  let B := (D.bind id).last id
  let H := (((W.up nat).up k).up id).up id
  let L := (((A.up nat).up k).up id).up id
  let J := (((F.up nat).up k).up id).up id
  let O' := (((o.up nat).up k).up id).up id
  let V := (((K'.up nat).up k).up id).up id
  let I' := ((I.up k).up id).up id
  let U' := (U.up id).up id
  let n := Block.nextCode (i := fun z => z.1.1.1.2) (u := fun z => z.1.1.2) O' V J I' U' G
  let check := (H.link G B).and ((B.inside L).and n)
  let act := Source.active (i := Prod.snd) (o.up nat) (T.up nat) I.term
  change cert _ v (.ex ((Existential.fromBounded (.mem none (some o.slot))).and
    (act.formula.and (.all (some K'.slot) (.ex (.ex check.code.formula)))))) = _
  rw [someOf (naturals P) _ _ _ ho,Adjusted.Game.step]
  apply iSup_congr
  intro i
  let y := add v (ground P i)
  rw [cert_and _ (infinite 2)]
  apply congrArg₂ (· ⊓ ·)
  · have e := active_value (i := Prod.snd) (o.up nat) (T.up nat) I.term y ho i
      (fun p => ref_value I (v := y) (small_nat P i) p)
    exact e
  · rw [each (kap P) _ _ cap]
    case h => exact hk
    apply iInf_congr
    intro a
    rw [cert_ex _ (infinite 2),Adjusted.Game.answer]
    apply iSup_congr
    intro u
    rw [cert_ex _ (infinite 2)]
    apply iSup_congr
    intro b
    let env := add (add (add y (vtx a)) u.val) b.val
    have eq := next_value (i := fun z => z.1.1.1.2) (u := fun z => z.1.1.2)
      env O' V J I' U' G ho hk i a rfl rfl
    change cert _ env (.fromBounded ((H.link G B).formula.and
      ((B.inside L).formula.and n.formula))) = _
    rw [cert_fromBounded _ (infinite 2),t_and,t_and]
    unfold n
    rw [eq]
    simp only [Context.Ref.link,Context.Ref.inside,truth_link,t_mem]
    rfl

theorem failure_value (cap : CollectsAt (width 2) P)
    (ho : v o.slot = ground P Ordinal.omega0)
    (hm : v M'.slot = ground P (ℵ₁ : Cardinal.{0}).ord)
    (hk : v K'.slot = ground P (height 2).ord)
    (δ' : Mu) (hd : v D.slot = below P _ δ') :
    val v (Block.failure o M' K' T S δ D F).formula =
      Adjusted.Game.failure (word (v T.slot)) (edgesAt (reals (v S.slot)) δ') (v F.slot) := by
  let C' := ((C.bind nat).bind nat).bind nat
  let i := ((C.last nat).up nat).up nat
  let j := ((C.bind nat).last nat).up nat
  let l := ((C.bind nat).bind nat).last nat
  let O' := ((o.up nat).up nat).up nat
  let T' := ((T.up nat).up nat).up nat
  let e := Source.edge (i := fun z => z.1.1.2) (j := fun z => z.1.2) (l := Prod.snd)
    O' T' i.term j.term l.term
  let a := ((C'.last k).up k).up k
  let b := ((C'.bind k).last k).up k
  let y := ((C'.bind k).bind k).last k
  let H := (((((F.up nat).up nat).up nat).up k).up k).up k
  let M₁ := (((((M'.up nat).up nat).up nat).up k).up k).up k
  let O₁ := ((O'.up k).up k).up k
  let S₁ := (((((S.up nat).up nat).up nat).up k).up k).up k
  let D₁ := (((((D.up nat).up nat).up nat).up k).up k).up k
  let no := Data.notLow M₁ O₁ S₁ (fun z => δ z.1.1.1.1.1.1) D₁
    (fun z => z.1.1.2) (fun z => z.1.2) Prod.snd a b y
  let u := H.link (((i.up k).up k).up k) a
  let t := H.link (((j.up k).up k).up k) b
  let w := H.link (((l.up k).up k).up k) y
  let body := u.code.and (t.code.and (w.code.and ((((e.up k).up k).up k).and no)))
  let someSlot {α : Type} (z : α) (f : Existential (Option α)) :=
    Existential.ex ((Existential.fromBounded (.mem none (some z))).and f)
  let k₁ := some (some (some K'.slot))
  change cert _ v (someSlot o.slot (someSlot (some o.slot) (someSlot (some (some o.slot))
    (someSlot k₁ (someSlot (some k₁) (someSlot (some (some k₁)) body.formula)))))) = _
  unfold someSlot k₁ Adjusted.Game.failure
  simp (disch := simp only [Language.Matrix.add_some,ho,hk]) only [someOf (naturals P),someOf (kap P)]
  apply iSup_congr
  intro n
  apply iSup_congr
  intro m
  apply iSup_congr
  intro r
  let env := add (add (add v (ground P n)) (ground P m)) (ground P r)
  have ed := edge_value (i := fun z => z.1.1.2) (j := fun z => z.1.2) (k := Prod.snd)
    O' T' i.term j.term l.term env ho n m r
    (fun p => ref_value i (v := env) (small_nat P n) p)
    (fun p => ref_value j (v := env) (small_nat P m) p)
    (fun p => ref_value l (v := env) (small_nat P r) p)
  apply iSup_congr
  intro x
  apply iSup_congr
  intro z
  apply iSup_congr
  intro d
  let ev := add (add (add env (vtx x)) (vtx z)) (vtx d)
  have neg := notLow_value (u := fun z => z.1.1.2) (w := fun z => z.1.2) (y' := Prod.snd)
    O₁ S₁ a b y ev M₁ (δ := fun z => δ z.1.1.1.1.1.1) D₁ cap ho hm δ' hd x z d rfl rfl rfl
  have lift : val ev (((e.up k).up k).up k).formula = val env e.formula := by
    simp only [val,Context.Code.up,cert_rename]
    rfl
  change cert _ ev (u.code.formula.and (t.code.formula.and (w.code.formula.and
    ((((e.up k).up k).up k).formula.and no.formula)))) = _
  simp only [cert_and _ (infinite 2)]
  apply congrArg₂ (· ⊓ ·)
  · simp only [u,Context.Bounded.code,cert_fromBounded _ (infinite 2),Context.Ref.link,truth_link]
    rfl
  apply congrArg₂ (· ⊓ ·)
  · simp only [t,Context.Bounded.code,cert_fromBounded _ (infinite 2),Context.Ref.link,truth_link]
    rfl
  apply congrArg₂ (· ⊓ ·)
  · simp only [w,Context.Bounded.code,cert_fromBounded _ (infinite 2),Context.Ref.link,truth_link]
    rfl
  exact congrArg₂ (· ⊓ ·) (lift.trans ed) neg
end Continuum.Adjusted.Compiled
end
