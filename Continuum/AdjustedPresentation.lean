import Continuum.AdjustedCalculations

/-! # The presentation witness ranges over all Boolean order isomorphisms -/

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
open SmallName.Compiled (Binary Reads agree agree_eq image_value imageLt bij_value
  checkedOrder_eq checkedOrder graph target idx o)
open Hereditary
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}

def Signs {g : Γ → Prop} (f : C.Both g) (v : C.Slot → Obj P) (x : Value P) (p : P) :=
  ((val v f.yes.formula).atCond p ↔ x.atCond p) ∧
    ((val v f.no.formula).atCond p ↔ (xᶜ).atCond p)

variable {s : C.Term a} {t : C.Term b}

theorem Computes.relation {R : BRel} {r : Binary P} (rd : Reads R r)
    (h : Computes s v x p) (g : Computes t v y p) :
    Signs (s.relation t R) v (r x y) p := by
  let A := (C.known a).keep b
  let B := (C.given a).known b
  constructor
  · simp only [Context.Term.relation]
    rw [h.use,(g.keep a x).use]
    simp only [val,Context.Bounded.code,cert_fromBounded _ (infinite 2)]
    rw [rd A B]
    rfl
  · simp only [Context.Term.relation]
    rw [h.use,(g.keep a x).use]
    simp only [val,Context.Bounded.code,cert_fromBounded _ (infinite 2),Context.Bounded.neg,
      t_neg]
    rw [rd A B]
    rfl

theorem Computes.link (h : Computes s v x p) (g : Computes t v y p) (Z : C.Ref d) :
    Signs (s.link t Z) v (bSet.pair x y ∈ᴮ v Z.slot) p := by
  constructor <;> simp only [Context.Term.link] <;> rw [h.use,(g.keep a x).use]
  · simp only [val,Context.Bounded.code,cert_fromBounded _ (infinite 2),Context.Ref.link,truth_link]
    rfl
  · simp only [val,Context.Bounded.code,cert_fromBounded _ (infinite 2),Context.Bounded.neg,
      Context.Ref.link,t_neg,truth_link]
    rfl

variable {i k : Γ → ℕ} {X : C.Term (fun γ => nat (i γ))} {Y : C.Term (fun γ => nat (k γ))}
    {l r : ℕ}

theorem Computes.natEq (h : Computes X v (ground P l) p) (g : Computes Y v (ground P r) p) :
    Signs (X.natEq Y) v (Value.const P (l = r)) p := by
  rw [← nat_eq]
  exact Computes.relation Reads.eq h g

theorem Computes.natLt (h : Computes X v (ground P l) p) (g : Computes Y v (ground P r) p) :
    Signs (X.natLt Y) v (Value.const P (l < r)) p := by
  have e : (ground P l ∈ᴮ ground P r) = Value.const P (l < r) :=
    Value.ext fun q => ⟨fun m => Nat.cast_lt.mp (lt_of_mem m),fun m => mem_lt (Nat.cast_lt.mpr m) q⟩
  rw [← e]
  exact Computes.relation Reads.lt h g

theorem Computes.pairNat (h : Computes X v (ground P l) p) (g : Computes Y v (ground P r) p)
    (o : C.Ref (fun _ => O)) (ho : v o.slot = ground P Ordinal.omega0) :
    Computes (X.pairNat Y o) v (ground P (Cantor.pair l r)) p := by
  let a := X.plus Y
  let rhs := (a.times (a.plus (Context.Term.numeral C 1))).plus
    ((Context.Term.numeral C 2).times Y)
  have b := h.plus g
  have m : Computes rhs v (ground P ((l+r)*(l+r+1)+2*r : ℕ)) p :=
    (b.times (b.plus (numeral_value _ 1 p))).plus ((numeral_value _ 2 p).times g)
  refine ⟨small_nat P _,fun z q d => ?_⟩
  let D := C.bind (id : H → H)
  let Z := (C.last id).up nat
  let N := D.last nat
  let f := ((Context.Term.numeral (D.bind nat) 2).times N.term).natEq ((rhs.up id).up nat)
  let body := ((Z.eq N).code.and f.yes).formula
  change (cert _ (add v z.val)
    (.ex ((Existential.fromBounded (.mem none (some (some o.slot)))).and body))).atCond q ↔ _
  rw [someOf (naturals P) _ _ _ (show add v z.val (some o.slot) = _ from ho)]
  have eq (i : ℕ) (u : P) (k : u ≤ q) :
      (cert (width 2) (add (add v z.val) (ground P i)) body).atCond u ↔
        (z.val =ᴮ ground P i).atCond u ∧ 2*i = (l+r)*(l+r+1)+2*r := by
    let env := add (add v z.val) (ground P i)
    have n : Computes N.term env (ground P i) u := ref_value N (small_nat P i) u
    have a' := (numeral_value (C := D.bind nat) env 2 u).times n
    have b' := (((m.down (k.trans d)).up id z.val).up nat (ground P i))
    change (cert _ _ ((Existential.fromBounded (.eq (some none) none)).and f.yes.formula)).atCond u ↔ _
    rw [cert_and _ (infinite 2),cert_fromBounded _ (infinite 2),truth,inf_at]
    exact and_congr Iff.rfl (a'.natEq b').1
  rw [some_at]
  constructor
  · intro w
    apply Value.regular
    intro u k
    obtain ⟨s,j,i,b⟩ := w u k
    obtain ⟨t,e⟩ := (eq i s (j.trans k)).mp b
    rw [← Cantor.equation] at e
    exact ⟨s,j,(show i = Cantor.pair l r by omega) ▸ t⟩
  · exact fun w u k => ⟨u,le_rfl,_,(eq _ u k).mpr ⟨Value.down _ k w,Cantor.equation _ _⟩⟩

open BooleanTest BooleanTest.Eval

theorem signs_iff {g h : Γ → Prop} {s : C.Both g} {t : C.Both h} {x y : Value P}
    (a : ∀ p, Signs s v x p) (b : ∀ p, Signs t v y p) :
    val v (s.iff t).yes.formula = agree x y := by
  have f : cert (width 2) v s.yes.formula = x := Value.ext fun p => (a p).1
  have g : cert (width 2) v s.no.formula = xᶜ := Value.ext fun p => (a p).2
  have l : cert (width 2) v t.yes.formula = y := Value.ext fun p => (b p).1
  have m : cert (width 2) v t.no.formula = yᶜ := Value.ext fun p => (b p).2
  simp only [val,Context.Both.iff,Context.Both.and,Context.Both.or,Context.Both.congr,
    Context.Both.neg,Context.Code.congr,Context.Code.or,Context.Code.and,cert_or,
    cert_and _ (infinite 2),f,g,l,m,agree_eq]

theorem bounded_signs {g : Γ → Prop} (t : C.Bounded g) (v : C.Slot → Obj P) (p : P) :
    Signs t.both v (truth t.formula v) p := by
  simp only [Signs,val,Context.Bounded.both,Context.Bounded.code,Context.Bounded.neg,
    cert_fromBounded _ (infinite 2),t_neg,iff_self,and_self]

variable {s f : Γ → H}
theorem compare_slot {u w : Γ → ℕ} (o : C.Ref (fun _ => O))
    (T : C.Ref s) (A : C.Ref a) (F : C.Ref f)
    (U : C.Ref (fun γ => nat (u γ))) (W : C.Ref (fun γ => nat (w γ)))
    (v : C.Slot → Obj P) (ho : v o.slot = ground P Ordinal.omega0)
    (m : Packed (width 2) (v T.slot)) (i j : ℕ)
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
    (v : C.Slot → Obj P) (i : Mu) (cap : CollectsAt (width 2) P)
    (ho : v o.slot = ground P Ordinal.omega0)
    (m : Packed (width 2) (v T.slot))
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
  rw [cert_ex _ (infinite 2)]
  have e (f : Bag P) : cert (width 2) (add v f.val) ((Existential.fromBounded root).and
      (.all (some o.slot) (.all (some (some o.slot)) body))) =
      orderName i (word (v T.slot)) (graph (Coordinates.nat P) (target P i) f.val) := by
    rw [cert_and _ (infinite 2),cert_fromBounded _ (infinite 2),← checkedOrder_eq,checkedOrder]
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
  obtain ⟨f,h⟩ := ((Slots.numbers P).prod (Slots.segment P ((Pattern.short i).trans old_le))).write (Function.uncurry g)
  have a : graph (Coordinates.nat P) (target P i) f.val = g :=
    funext fun x => funext fun y => congrFun h (x,y)
  exact le_iSup_of_le f (by rw [a])

theorem present_value (i : Mu) (cap : CollectsAt (width 2) P) (u : Bag P) :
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
    ref_value (o.up id) (v := v) (Packed.ground_packed (infinite 2) _ (l.trans old_le)) p
  have g : Computes (idx.up id).term v (ground P (indexOrd i)) p :=
    ref_value (idx.up id) (v := v) (Packed.ground_packed (infinite 2) _ (r.trans old_le)) p
  have n : Computes N v (ground P (Ordinal.omega0 + indexOrd i)) p :=
    Computes.addOrd (w := fun z : ULift.{1} Mu × H => indexOrd z.1.down) l r (Pattern.short i) h g
  change (val v (N.use body).formula).atCond p ↔ _
  exact (n.use body).trans (iff_of_eq (congrArg (fun b : Value P => b.atCond p) E))

end Continuum.Adjusted.Compiled
end
