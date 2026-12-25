import Continuum.GraphSlots

/-! # The full-domain presentation check on new words and new bijections -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}
namespace Compiled
open Hereditary BooleanTest.Game
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}

open BooleanTest BooleanTest.Eval

theorem signs_iff {g h : Γ → Prop} {s : C.Both g} {t : C.Both h} {x y : Value P}
    (a : ∀ p, Signs s v x p) (b : ∀ p, Signs t v y p) :
    val v (s.iff t).yes.formula = agree x y := by
  have f : cert (ℵ_ 2) v s.yes.formula = x := Value.ext fun p => (a p).1
  have g : cert (ℵ_ 2) v s.no.formula = xᶜ := Value.ext fun p => (a p).2
  have l : cert (ℵ_ 2) v t.yes.formula = y := Value.ext fun p => (b p).1
  have m : cert (ℵ_ 2) v t.no.formula = yᶜ := Value.ext fun p => (b p).2
  simp only [val,Context.Both.iff,Context.Both.and,Context.Both.or,Context.Both.congr,
    Context.Both.neg,Context.Code.congr,Context.Code.or,Context.Code.and,cert_or,
    cert_and _ Packing.bk,f,g,l,m,agree_eq]

theorem bounded_signs {g : Γ → Prop} (t : C.Bounded g) (v : C.Slot → Obj P) (p : P) :
    Signs t.both v (truth t.formula v) p := by
  simp only [Signs,val,Context.Bounded.both,Context.Bounded.code,Context.Bounded.neg,
    cert_fromBounded _ Packing.bk,t_neg,iff_self,and_self]

variable {s f : Γ → H}
theorem compare_slot {u w : Γ → ℕ} (o : C.Ref (fun _ => O))
    (T : C.Ref s) (A : C.Ref a) (F : C.Ref f)
    (U : C.Ref (fun γ => nat (u γ))) (W : C.Ref (fun γ => nat (w γ)))
    (v : C.Slot → Obj P) (ho : v o.slot = ground P Ordinal.omega0)
    (m : Packed (ℵ_ 2) (v T.slot)) (i j : ℕ)
    (hi : v U.slot = ground P i) (hj : v W.slot = ground P j) :
    val v (((U.term.pairNat W.term o).relation T.term BRel.lt).iff
      (F.imageLt A U W).both).yes.formula = agree (word (v T.slot) (Cantor.pair i j))
        (imageLt (v A.slot) (v F.slot) (ground P i) (ground P j)) := by
  have h (p : P) : Computes U.term v (ground P i) p :=
    hi ▸ ref_value U (v := v) (hi.symm ▸ small_nat P i) p
  have g (p : P) : Computes W.term v (ground P j) p :=
    hj ▸ ref_value W (v := v) (hj.symm ▸ small_nat P j) p
  have t (p : P) : Signs ((U.term.pairNat W.term o).relation T.term BRel.lt) v
      (word (v T.slot) (Cantor.pair i j)) p :=
    Computes.relation Reads.lt ((h p).pairNat (g p) o ho) (ref_value T m p)
  rw [signs_iff t (bounded_signs _ v),image_value A F v U W,hi,hj]

theorem present_check (o : C.Ref (fun _ => O)) (T : C.Ref s) (A : C.Ref a)
    (v : C.Slot → Obj P) (i : Mu) (cap : Collects (ℵ_ 2) P)
    (ho : v o.slot = ground P Ordinal.omega0)
    (m : Packed (ℵ_ 2) (v T.slot))
    (len : v A.slot = ground P (Ordinal.omega0 + indexOrd i)) :
    val v (Pattern.check o T A).formula = ⨆ g, orderName i (word (v T.slot)) g := by
  let D := C.bind id
  let u := (D.last nat).up nat
  let w := (D.bind nat).last nat
  let F := C.last id
  let O' := ((o.up id).up nat).up nat
  let T' := ((T.up id).up nat).up nat
  let A' := ((A.up id).up nat).up nat
  let F' := (F.up nat).up nat
  let body := (((u.term.pairNat w.term O').relation T'.term BRel.lt).iff
    (F'.imageLt A' u w).both).yes.formula
  let root := (F.bij (o.up id) (A.up id)).formula
  change cert _ v (.ex ((Existential.fromBounded root).and
    (.all (some o.slot) (.all (some (some o.slot)) body)))) = _
  rw [cert_ex _ Packing.bk]
  have e (f : Bag P) : cert (ℵ_ 2) (add v f.val) ((Existential.fromBounded root).and
      (.all (some o.slot) (.all (some (some o.slot)) body))) =
      orderName i (word (v T.slot)) (graph (Coordinates.nat P) (target P i) f.val) := by
    rw [cert_and _ Packing.bk,cert_fromBounded _ Packing.bk,← checkedOrder_eq,checkedOrder]
    apply congrArg₂ (· ⊓ ·)
    · rw [← ho,← len]
      exact bij_value (o.up id) (A.up id) F (add v f.val)
    · rw [each (naturals P) _ _ cap]
      case h => exact ho
      apply iInf_congr
      intro a
      rw [each (naturals P) _ _ cap]
      case h => exact ho
      apply iInf_congr
      intro b
      rw [← len]
      have slot := compare_slot (C := (D.bind nat).bind nat) (u := fun z => z.1.2) (w := Prod.snd) O' T' A' F' u w
        (add (add (add v f.val) (ground P a)) (ground P b)) ho m a b rfl rfl
      exact slot
  simp only [e]
  refine le_antisymm (iSup_le fun f => le_iSup_of_le (graph (Coordinates.nat P)
    (target P i) f.val) le_rfl) (iSup_le fun g => ?_)
  obtain ⟨f,h⟩ := ((Slots.numbers P).prod (Slots.segment P (Pattern.short i))).write (Function.uncurry g)
  have a : graph (Coordinates.nat P) (target P i) f.val = g :=
    funext fun x => funext fun y => congrFun h (x,y)
  exact le_iSup_of_le f (by rw [a])

theorem present_value (i : Mu) (cap : Collects (ℵ_ 2) P) (u : Bag P) :
    val (env i u.val) present = ⨆ g, orderName i (word u.val) g := by
  let ℓ := fun z : ULift.{1} Mu × H => Pattern.length z.1.down
  let N : pres.Term ℓ :=
    Tagged.add (C := pres) (fun _ => Ordinal.omega0) (fun z => indexOrd z.1.down)
      (s := fun _ => Ordinal.card_omega0.le.trans Packing.bk)
      (t := fun z => (indexOrd_countable z.1.down).trans Packing.bk)
      (u := fun z => Pattern.short z.1.down) (o.up id).term (idx.up id).term
  let t := base.last id
  let body := Pattern.check ((o.up id).keep ℓ) (t.keep ℓ) (pres.known ℓ)
  let v := env i u.val
  let w := add v (ground P (Ordinal.omega0 + indexOrd i))
  have E := present_check ((o.up id).keep ℓ) (t.keep ℓ) (pres.known ℓ) w i cap rfl u.property rfl
  have l := Ordinal.card_omega0.le.trans Packing.bk
  have r := (indexOrd_countable i).trans Packing.bk
  apply Value.ext
  intro p
  have h : Computes (o.up id).term v (ground P Ordinal.omega0) p :=
    ref_value (o.up id) (v := v) (Packed.ground_packed Packing.bk _ l) p
  have g : Computes (idx.up id).term v (ground P (indexOrd i)) p :=
    ref_value (idx.up id) (v := v) (Packed.ground_packed Packing.bk _ r) p
  have n : Computes N v (ground P (Ordinal.omega0 + indexOrd i)) p :=
    Computes.addOrd (w := fun z : ULift.{1} Mu × H => indexOrd z.1.down) l r (Pattern.short i) h g
  change (val v (N.use body).formula).atCond p ↔ _
  exact (n.use body).trans (iff_of_eq (congrArg (fun b : Value P => b.atCond p) E))

end Compiled

end Continuum.SmallName
end
