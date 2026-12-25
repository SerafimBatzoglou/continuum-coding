import Continuum.AdjustedBinders

/-! # Reading terms and ordinal images with witnesses bounded by the second beth -/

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

open SmallName.Compiled (succ_graph)
open Hereditary
variable {Γ : Type*} {Δ : Type*} {C : Context Γ} {D : Context Δ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}

abbrev val (v : α → Obj P) (φ : Existential α) := cert (width 2) v φ

structure Computes (t : C.Term a) (v : C.Slot → Obj P) (x : Obj P) (p : P) : Prop where
  small : Packed (width 2) x
  graph : ∀ z : Bag P, ∀ q ≤ p,
    (val (add v z.val) t.graph.formula).atCond q ↔ (z.val =ᴮ x).atCond q

variable {t : C.Term a}

theorem Computes.down (h : Computes t v x p) (l : q ≤ p) : Computes t v x q :=
  ⟨h.small,fun z r k => h.graph z r (k.trans l)⟩

theorem Computes.replace (h : Computes t v x p) (s : Packed (width 2) y)
    (e : (x =ᴮ y).atCond p) : Computes t v y p := by
  refine ⟨s,fun z q l => (h.graph z q l).trans ?_⟩
  exact ⟨fun u => eq_trans u (Value.down _ l e),fun u => eq_trans u (eq_flip (Value.down _ l e))⟩

theorem Computes.congr (h : Computes t v x p) (e : ∀ γ, a γ = b γ) :
    Computes (t.congr e) v x p := ⟨h.small,h.graph⟩

theorem Computes.pull (h : Computes t v x p) (f : Δ → Γ) (r : C.Slot → D.Slot)
    (e : ∀ δ i, D.env δ (r i) = C.env (f δ) i) {w : D.Slot → Obj P}
    (hw : w ∘ r = v) : Computes (t.pull f r e) w x p := by
  refine ⟨h.small,fun z q l => ?_⟩
  have eq : add w z.val ∘ Option.map r = add v z.val := by
    rw [← hw]
    funext i
    cases i <;> rfl
  change (cert _ _ (t.graph.formula.rename (Option.map r))).atCond _ ↔ _
  rw [cert_rename,eq]
  exact h.graph z q l

theorem Computes.up {X : Type*} (h : Computes t v x p) (e : X → H) (u : Obj P) :
    Computes (t.up e) (add v u) x p :=
  h.pull _ _ _ rfl

theorem Computes.keep (h : Computes t v x p) (b : Γ → H) (u : Obj P) :
    Computes (t.keep b) (add v u) x p := h.pull _ _ _ rfl

theorem Computes.use (h : Computes t v x p) {b : Γ → Prop} (f : (C.given a).Code b) :
    (val v (t.use f).formula).atCond p ↔ (val (add v x) f.formula).atCond p := by
  have inf := infinite 2
  change (cert _ _ (.ex (t.graph.formula.and f.formula))).atCond _ ↔ _
  rw [cert_ex _ inf,some_at]
  constructor
  · intro u
    apply Value.regular
    intro q l
    obtain ⟨r,k,z,w⟩ := u q l
    rw [cert_and _ inf] at w
    refine ⟨r,k,cert_subst _ w.2 ?_⟩
    rintro (_|j)
    · exact (h.graph z r (k.trans l)).mp w.1
    · exact eq_refl _ _
  · intro u q l
    refine ⟨q,le_rfl,⟨x,h.small⟩,?_⟩
    rw [cert_and _ inf]
    exact ⟨(h.graph ⟨x,h.small⟩ q l).mpr (eq_refl _ _),Value.down _ l u⟩

theorem ref_value (i : C.Ref a) (h : Packed (width 2) (v i.slot)) (p : P) :
    Computes i.term v (v i.slot) p := by
  refine ⟨h,fun z q _ => ?_⟩
  change (cert _ _ (.fromBounded (.eq none (some i.slot)))).atCond _ ↔ _
  rw [cert_fromBounded _ (infinite 2),truth]
  rfl

theorem Computes.pair {u : C.Term b} (h : Computes t v x p) (g : Computes u v y p) :
    Computes (t.pair u) v (bSet.pair x y) p := by
  refine ⟨Packed.pair (infinite 2) h.small g.small,fun z q l => ?_⟩
  simp only [Context.Term.pair]
  rw [((h.down l).up id z.val).use,(((g.down l).up id z.val).keep _ x).use]
  simp only [val,Context.Ref.pair,Context.Bounded.code,cert_fromBounded _ (infinite 2),
    truth_pair]
  rfl

theorem small_nat (P : Type) [Preorder P] [Nonempty P] (n : ℕ) :
    Packed (width 2) (ground P n) := Packed.ground_packed (infinite 2) _ ((Context.Term.cardNat _).trans old_le)

theorem numeral_value (v : C.Slot → Obj P) (n : ℕ) (p : P) :
    Computes (Context.Term.numeral C n) v (ground P n) p := by
  induction n with
  | zero =>
    refine ⟨small_nat P _,fun z q _ => ?_⟩
    change (cert _ _ (.fromBounded (.all none (.neg (.eq none none))))).atCond q ↔ _
    rw [cert_fromBounded _ (infinite 2),truth,Internal.eq_iff]
    simp only [Language.Matrix.add_none,truth,bSet.bv_eq_refl,compl_top,all_at,imp,imp_at]
    have emp (y : Obj P) (r : P) : ¬ (y ∈ᴮ ground P (0 : ℕ)).atCond r := by
      intro h
      obtain ⟨_,_,b,lt,_⟩ := (mem_ground ..).mp h r le_rfl
      exact (not_lt_of_ge (by simp : ((0 : ℕ) : Ordinal) ≤ b)) lt
    exact ⟨fun h y r l => iff_of_false (h y r l) (emp y r),
      fun h y r l m => emp y r ((h y r l).mp m)⟩
  | succ n ih =>
    refine ⟨small_nat P _,fun z q l => ?_⟩
    rw [Context.Term.numeral]
    simp only [Context.Term.successor]
    rw [((ih.down l).up id z.val).use]
    simp only [val,Context.Code.congr,Context.Bounded.code,cert_fromBounded _ (infinite 2),
      Context.Term.succTest,Context.Ref.inside,Context.Ref.subset,Context.Bounded.and,
      Context.Ref.ball,Context.Bounded.or,Context.Ref.eq,Language.Matrix.subset,truth_or,truth,
      Context.Ref.up,Context.Ref.keep,Context.known,Context.last,Language.Matrix.add_none,
      Language.Matrix.add_some]
    rw [succ_graph]

theorem cert_ground (v : α → H) (φ : Existential α) (h : φ.holds v) (p : P) :
    (val (liftH P ∘ v) φ).atCond p := by
  obtain ⟨w,u⟩ := h
  refine pick_at (⟨_,liftH_packed w⟩ : Bag P) ?_
  have e : add (liftH P ∘ v) (liftH P w) = liftH P ∘ add v w := by
    funext i
    cases i <;> rfl
  change (truth φ.check (add _ (liftH P w))).atCond _
  rw [e,ground_matrix]
  exact u

open SmallName.Compiled (Binary Reads isoGraph onto from_source rigid_images bothCtx lhs rhs)
def orderType (r : Binary P) (A B : Obj P) :=
  ordinalValue B ⊓ ⨆ f : Bag P, isoGraph r A B f.val

section
variable {Γ : Type 1} {C : Context Γ} {a b g : Γ → H} (A : C.Ref a) (B : C.Ref b)
    (F : C.Ref g) (v : C.Slot → Obj P)
theorem type_value {R : BRel} {r : Binary P} (rd : Reads R r) :
    val v (R.typeCheck A B).formula = orderType r (v A.slot) (v B.slot) := by
  have inf := infinite 2
  unfold Reads at rd
  simp only [val,BRel.typeCheck,Context.Code.and,Context.any,Context.Bounded.code,
    cert_and _ inf,cert_fromBounded _ inf,cert_ex _ inf,Context.Ref.ord,truth_ordinal,
    Context.Bounded.and,Context.Ref.bij,Context.Ref.ball,Context.Bounded.iff,Context.Bounded.congr,
    Context.Bounded.imp,truth_imp,truth,rd,Context.Ref.imageLt,Context.Ref.bex,Context.Ref.link,
    Context.Ref.eq,Context.Ref.inside,truth_exists,truth_link,Context.Ref.up,Context.last,
    Language.Matrix.add_none,Language.Matrix.add_some]
  rfl

end

variable {A B D' F G : Obj P} {r : Binary P}

theorem type_inclusion (f : (orderType r A B).atCond p) (g : (orderType r A D').atCond p)
    (l : q ≤ p) (m : (x ∈ᴮ B).atCond q) : (x ∈ᴮ D').atCond q := by
  have b := ((Internal.ordinal_iff ..).mp f.1).1
  have d := ((Internal.ordinal_iff ..).mp g.1).1
  apply Value.regular
  intro v z
  obtain ⟨r,h,F,e⟩ := (some_at ..).mp f.2 v (z.trans l)
  obtain ⟨s,k,G,e'⟩ := (some_at ..).mp g.2 r (h.trans (z.trans l))
  have sq := k.trans (h.trans z)
  obtain ⟨u,i,y,a⟩ := onto e.1 k (Value.down _ sq m)
  obtain ⟨n,t,w,a'⟩ := from_source e'.1 i a.src
  have np := t.trans (i.trans (sq.trans l))
  have eq := rigid_images (Value.down _ (t.trans (i.trans k)) e) (Value.down _ (t.trans i) e')
    (fun _ _ _ j => b _ _ _ (j.trans np)) (fun _ _ _ j => d _ _ _ (j.trans np))
    le_rfl (a.down t) a'
  exact ⟨n,t.trans (i.trans (k.trans h)),mem_subst (eq_flip eq) (eq_refl _ _) a'.tgt⟩

theorem type_unique (f : (orderType r A B).atCond p) (g : (orderType r A D').atCond p) :
    (B =ᴮ D').atCond p :=
  (Internal.eq_iff ..).mpr fun _ _ l => ⟨type_inclusion f g l,type_inclusion g f l⟩

theorem from_ground_type {R : BRel} (rd : Reads R r) (a b : H)
    (h : R.TypeOf a b) (p : P) : (orderType r (liftH P a) (liftH P b)).atCond p := by
  have e := cert_ground _ _ (((R.typeCheck lhs rhs).correct (a,b)).mpr h) p
  rw [type_value lhs rhs _ rd] at e
  exact e

theorem orderType_replace {R : BRel} (rd : Reads R r)
    (h : (orderType r A B).atCond p) (e : (B =ᴮ D').atCond p) :
    (orderType r A D').atCond p := by
  let v : bothCtx.Slot → Obj P := fun i => if i then B else A
  let w : bothCtx.Slot → Obj P := fun i => if i then D' else A
  change (orderType r (v lhs.slot) (v rhs.slot)).atCond p at h
  change (orderType r (w lhs.slot) (w rhs.slot)).atCond p
  rw [← type_value lhs rhs _ rd] at h ⊢
  refine cert_subst _ h ?_
  rintro (_|_)
  · exact eq_refl _ _
  · exact e

theorem Computes.typeOf {Γ : Type 1} {C : Context Γ} {a b : Γ → H}
    {s : C.Term a} {v : C.Slot → Obj P} {R : BRel} (rd : Reads R r)
    (valid : ∀ γ z, R.TypeOf (a γ) z ↔ z = b γ)
    {A B : H} (m : Computes s v (liftH P A) p) (h : R.TypeOf A B) :
    Computes (s.typeOf R valid) v (liftH P B) p := by
  refine ⟨liftH_packed _,fun z q l => ?_⟩
  simp only [Context.Term.typeOf]
  rw [((m.down l).up id z.val).use]
  simp only [Context.Code.congr]
  rw [type_value ((C.bind id).known (fun z => a z.1)) ((C.last id).keep (fun z => a z.1)) _ rd]
  have g := from_ground_type rd A B h q
  exact ⟨fun u => type_unique u g,fun e => orderType_replace rd g (eq_flip e)⟩

end Continuum.Adjusted.Compiled
end
