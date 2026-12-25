import Continuum.RaisedComputation

/-! # Uniqueness of order types for the actual adjusted segments -/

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
open Values (lhs rhs bothCtx)

def orderType (m : ℕ) (r : Binary P) (A B : Obj P) :=
  ordinalValue B ⊓ ⨆ f : Candidates (width m) P, isoGraph r A B f.val

section
variable {Γ : Type 1} {C : Context m Γ} {a b g : Γ → (V m)} (A : C.Ref a) (B : C.Ref b)
    (F : C.Ref g) (v : C.Slot → Obj P)
theorem type_value {R : BRel m} {r : Binary P} (rd : Reads R r) :
    cert (width m) v (R.typeCheck A B).formula = orderType m r (v A.slot) (v B.slot) := by
  have inf := infinite m
  unfold Reads at rd
  simp only [BRel.typeCheck,Context.Code.and,Context.any,Context.Bounded.code,
    cert_and _ inf,cert_fromBounded _ inf,cert_ex _ inf,Context.Ref.ord,truth_ordinal,
    Context.Bounded.and,Context.Ref.bij,Context.Ref.ball,Context.Bounded.iff,Context.Bounded.congr,
    Context.Bounded.imp,truth_imp,truth,rd,Context.Ref.imageLt,Context.Ref.bex,Context.Ref.link,
    Context.Ref.eq,Context.Ref.inside,truth_exists,truth_link,Context.Ref.up,Context.last,
    Language.Matrix.add_none,Language.Matrix.add_some]
  rfl

end

variable {A B D' F G : Obj P} {r : Binary P}
open SmallName.Compiled (onto from_source rigid_images)

theorem type_inclusion (f : (orderType m r A B).atCond p) (g : (orderType m r A D').atCond p)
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

theorem type_unique (f : (orderType m r A B).atCond p) (g : (orderType m r A D').atCond p) :
    (B =ᴮ D').atCond p :=
  (Internal.eq_iff ..).mpr fun _ _ l => ⟨type_inclusion f g l,type_inclusion g f l⟩

theorem orderType_replace {R : BRel m} (rd : Reads R r)
    (h : (orderType m r A B).atCond p) (e : (B =ᴮ D').atCond p) :
    (orderType m r A D').atCond p := by
  let v : (bothCtx m).Slot → Obj P := fun i => if i then B else A
  let w : (bothCtx m).Slot → Obj P := fun i => if i then D' else A
  change (orderType m r (v lhs.slot) (v rhs.slot)).atCond p at h
  change (orderType m r (w lhs.slot) (w rhs.slot)).atCond p
  rw [← type_value lhs rhs _ rd] at h ⊢
  refine cert_subst _ h ?_
  rintro (_|_)
  · exact eq_refl _ _
  · exact e

theorem Computes.typeOf {Γ : Type 1} {C : Context m Γ} {a b : Γ → (V m)}
    {s : C.Term a} {v : C.Slot → Obj P} {R : BRel m} (rd : Reads R r)
    (valid : ∀ γ z, R.TypeOf (a γ) z ↔ z = b γ)
    {A B : Obj P} (u : Computes s v A p) (small : Packed (width m) B)
    (h : (orderType m r A B).atCond p) :
    Computes (s.typeOf R valid) v B p := by
  refine ⟨small,fun z q l => ?_⟩
  simp only [Context.Term.typeOf]
  rw [((u.down l).up id z.val).use]
  simp only [Context.Code.congr]
  rw [type_value ((C.bind id).known (fun z => a z.1)) ((C.last id).keep (fun z => a z.1)) _ rd]
  have g := Value.down _ l h
  exact ⟨fun u => type_unique u g,fun e => orderType_replace rd g (eq_flip e)⟩

end Continuum.FiniteHeight.Raised
end
