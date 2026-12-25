import Continuum.AdjustedPresentation

/-! # Coding and testing countable order types in an adjusted extension -/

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
open SmallName.Compiled (Reads codeGraph mu_slot injection_value agree_reads relation_value)
open Hereditary
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}
open BooleanTest BooleanTest.Eval Iteration.Final

variable {s f : Γ → H} (I : C.Ref a) (F : C.Ref f) (R : C.Ref s)
    (O' : C.Ref (fun _ => O)) (v : C.Slot → Obj P) (i : Mu)

theorem initial (P : Type) [Preorder P] [Nonempty P] (j : Mu) :
    Enumeration (indexOrd j) (below P (indexOrd j)) :=
  ordinals P ((indexOrd_countable _).trans (infinite 2))

theorem domain_value (cap : CollectsAt (width 2) P) (hi : v I.slot = ground P (indexOrd i))
    (ho : v O'.slot = ground P Ordinal.omega0) (m : Packed (width 2) (v R.slot)) :
    val v (High.domainBit I F R O').formula =
      ⨅ j, reads (word (v R.slot) (2*j)) (lit (⨆ x, codeGraph (v F.slot) i x j)) := by
  let x := C.last nat
  let t := (Context.Term.numeral (C.bind nat) 2).times x.term
  let bit := t.relation (R.up nat).term BRel.lt
  let found := (I.up nat).bex (((F.up nat).up id).link ((C.bind nat).last id) (x.up id))
  change cert _ v (.all O'.slot (bit.iff found.both).yes.formula) = _
  rw [each (naturals P) _ _ cap _ ho]
  apply iInf_congr
  intro j
  let w := add v (ground P j)
  have b (p : P) : Signs bit w (word (v R.slot) (2*j)) p := by
    have a : Computes x.term w (ground P j) p := ref_value x (v := w) (small_nat P j) p
    exact Computes.relation Reads.lt ((numeral_value _ 2 p).times a) (ref_value (R.up nat) m p)
  change val w _ = _
  rw [signs_iff b (bounded_signs found w),agree_reads]
  simp only [found,Context.Ref.bex,Context.Ref.link,Context.Ref.up,Context.last]
  rw [bex (initial P i)]
  case h => exact hi
  simp only [truth_link]
  rfl

theorem order_value (cap : CollectsAt (width 2) P) (hi : v I.slot = ground P (indexOrd i))
    (ho : v O'.slot = ground P Ordinal.omega0) (m : Packed (width 2) (v R.slot)) :
    val v (High.orderBit I F R O').formula =
      ⨅ j, ⨅ k, reads (word (v R.slot) (2*Cantor.pair j k+1))
        (lit (⨆ a, ⨆ b, codeGraph (v F.slot) i a j ⊓
          (codeGraph (v F.slot) i b k ⊓ Value.const P (a < b)))) := by
  let D := (C.bind nat).bind nat
  let x := (C.last nat).up nat
  let y := (C.bind nat).last nat
  let o := (O'.up nat).up nat
  let t := ((Context.Term.numeral D 2).times (x.term.pairNat y.term o)).plus (Context.Term.numeral D 1)
  let bit := t.relation ((R.up nat).up nat).term BRel.lt
  let A := (I.up nat).up nat
  let G := (F.up nat).up nat
  let rel := High.relation A G x y
  change cert _ v (.all O'.slot (.all (some O'.slot) (bit.iff rel.both).yes.formula)) = _
  rw [each (naturals P) _ _ cap _ ho]
  apply iInf_congr
  intro j
  rw [each (naturals P) _ _ cap]
  case h => exact ho
  apply iInf_congr
  intro k
  let w := add (add v (ground P j)) (ground P k)
  have b (p : P) : Signs bit w (word (v R.slot) (2*Cantor.pair j k+1)) p := by
    have a : Computes x.term w (ground P j) p := ref_value x (v := w) (small_nat P j) p
    have a' : Computes y.term w (ground P k) p := ref_value y (v := w) (small_nat P k) p
    have val := ((numeral_value _ 2 p).times (a.pairNat a' o ho)).plus (numeral_value _ 1 p)
    exact Computes.relation Reads.lt val (ref_value ((R.up nat).up nat) m p)
  change val w _ = _
  rw [signs_iff b (bounded_signs rel w),agree_reads]
  unfold rel
  rw [relation_value A G w i x y hi (m := j) (n := k) rfl rfl]
  rfl

theorem code_value {j : Γ → Mu} (J : C.Ref (fun γ => Addresses.m (j γ)))
    (cap : CollectsAt (width 2) P) (hi : v J.slot = ground P (indexOrd i))
    (ho : v O'.slot = ground P Ordinal.omega0) (m : Packed (width 2) (v R.slot)) :
    val v (High.code j J R O').formula =
      ⨆ g, Full.code (word (v R.slot)) i g := by
  let f := C.last id
  let A := J.up id
  let B := O'.up id
  let T := R.up id
  let body := (High.inject A B f).code.and
    ((High.domainBit A f T B).and (High.orderBit A f T B))
  change cert _ v (.ex body.formula) = _
  rw [cert_ex _ (infinite 2)]
  have eq (z : Bag P) : cert (width 2) (add v z.val) body.formula =
      Full.code (word (v R.slot)) i (codeGraph z.val i) := by
    let w := add v z.val
    simp only [body,Context.Code.and,cert_and _ (infinite 2),Context.Bounded.code,
      cert_fromBounded _ (infinite 2)]
    rw [injection_value A f B w i hi ho]
    have d := domain_value A f T B w i cap hi ho m
    have o := order_value A f T B w i cap hi ho m
    unfold val at d o
    rw [d,o,inf_assoc]
    rfl
  simp only [eq]
  refine le_antisymm (iSup_le fun z => le_iSup_of_le (codeGraph z.val i) le_rfl)
    (iSup_le fun g => ?_)
  obtain ⟨z,h⟩ := ((Slots.segment P ((indexOrd_countable i).trans (infinite 2))).prod
    (Slots.numbers P)).write (Function.uncurry g)
  have e : codeGraph z.val i = g := funext fun x => funext fun y => congrFun h (x,y)
  exact le_iSup_of_le z (by rw [e])

theorem high_value (M' : C.Ref (fun _ => M)) {δ : Γ → Mu}
    (D : C.Ref (fun γ => Addresses.m (δ γ)))
    (cap : CollectsAt (width 2) P) (hm : v M'.slot = ground P (ℵ₁ : Cardinal.{0}).ord)
    (hd : v D.slot = below P _ i)
    (ho : v O'.slot = ground P Ordinal.omega0) (m : Packed (width 2) (v R.slot)) :
    val v (High.notLow M' O' R δ D).formula = Full.above (word (v R.slot)) i := by
  let j := C.last Addresses.m
  let Z := High.code Prod.snd j (R.up Addresses.m) (O'.up Addresses.m)
  let k := (j.inside (D.up Addresses.m)).neg
  change cert _ v (.ex ((Existential.fromBounded (.mem none (some M'.slot))).and
    (k.code.and Z).formula)) = _
  rw [someOf (mu P) _ _ _ hm,Full.above]
  apply iSup_congr
  intro a
  let w := add v (below P _ a)
  have code := code_value (R.up Addresses.m) (O'.up Addresses.m) w a j cap
    (mu_slot P a) ho m
  unfold val at code
  change cert _ w ((Existential.fromBounded (.neg (.mem none (some D.slot)))).and
    Z.formula) = _
  rw [cert_and _ (infinite 2),cert_fromBounded _ (infinite 2),t_neg,t_mem]
  unfold Z
  rw [code,Coordinates.binary_eq]
  change ((below P _ a ∈ᴮ v D.slot)ᶜ ⊓ _) = _
  rw [hd,slot_mem,const_neg,not_lt]
  exact le_antisymm (fun _ h => pick_at (show i ≤ a from h.1) h.2)
    (iSup_le fun l _ h => ⟨l,h⟩)
end Continuum.Adjusted.Compiled
end
