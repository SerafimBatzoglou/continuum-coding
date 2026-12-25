import Continuum.RaisedImages

/-! # Decoder operations on arbitrary small names -/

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
open Values (Operation maxValue maxCheck restrictValue)

structure Realizes {f : (V m) → (V m) → (V m) → Prop} (check : Operation f)
    (compute : Obj P → Obj P → Obj P → Value P) : Prop where
  eval : ∀ {Δ : Type 1} {D : Context m Δ} {a b d : Δ → (V m)}
    (A : D.Ref a) (B : D.Ref b) (Z : D.Ref d) (v : D.Slot → Obj P),
    cert (width m) v (check A B Z).formula = compute (v A.slot) (v B.slot) (v Z.slot)
  unique : ∀ {x y z w : Obj P} {p : P},
    (compute x y z).atCond p → (compute x y w).atCond p → (z =ᴮ w).atCond p

variable {f : (V m) → (V m) → (V m) → Prop} {check : Operation f} {compute : Obj P → Obj P → Obj P → Value P}

theorem Computes.two (r : Realizes check compute)
    (valid : ∀ γ z, f (a γ) (b γ) z ↔ z = d γ)
    {A B Z : Obj P} {s : C.Term a} {t : C.Term b}
    (ms : Computes s v A p) (n : Computes t v B p)
    (small : Packed (width m) Z) (h : (compute A B Z).atCond p) : Computes (s.computeTwo t f check valid) v Z p := by
  refine ⟨small,fun z q l => ?_⟩
  let a' := fun z : Γ × (V m) => a z.1
  let b' := fun z : Γ × (V m) => b z.1
  let A' := ((C.bind id).known a').keep b'
  let B' := ((C.bind id).given a').known b'
  let Z' := ((C.last id).keep a').keep b'
  let w := fun x : Obj P => add (add (add v x) A) B
  simp only [Context.Term.computeTwo]
  rw [((ms.down l).up id z.val).use,(((n.down l).up id z.val).keep a' A).use]
  change (cert (width m) (w z.val) (check A' B' Z').formula).atCond q ↔ _
  have g := Value.down _ l h
  constructor
  · rw [r.eval A' B' Z']
    exact fun u => r.unique u g
  · intro e
    have t : (cert (width m) (w Z) (check A' B' Z').formula).atCond q := by
      rw [r.eval A' B' Z']; exact g
    refine cert_subst _ t ?_
    rintro (_|(_|(_|i)))
    · exact eq_refl _ _
    · exact eq_refl _ _
    · exact eq_flip e
    · exact eq_refl _ _

theorem product_realizes (P : Type) [Preorder P] [Nonempty P] :
    Realizes (m := m) (f := Context.Term.Product) Context.Term.productCheck (rectangle (P := P)) where
  eval := by
    intro Δ D a b d A B Z v
    simp only [Context.Term.productCheck,Context.Bounded.code,cert_fromBounded _ (infinite m),
      Context.Ref.bex,Context.Bounded.and,Context.Ref.ball,Context.Ref.pair,Context.Ref.up,
      Context.last,truth_exists,truth_pair,truth,Language.Matrix.add_none,Language.Matrix.add_some,
      exists_equal,rectangle]
  unique := (Values.product_realizes (m := m) P).unique

theorem sum_realizes (P : Type) [Preorder P] [Nonempty P] :
    Realizes (m := m) (f := fun x y => Tagged.SumTest x y (nat 0) (nat 1)) Tagged.check (sumSet (P := P)) where
  eval := by
    intro Δ D a b d A B Z v
    apply Value.ext
    intro p
    simp only [Tagged.check]
    rw [(numeral_value v 0 p).use,
      (numeral_value (C := D.given (fun _ => nat 0)) (add v (ground P (0 : ℕ))) 1 p).use]
    simp only [Tagged.raw,Context.Bounded.code,cert_fromBounded _ (infinite m),
      Context.Ref.bex,Context.Bounded.and,Context.Bounded.or,Context.Ref.ball,Context.Ref.pair,
      Context.Ref.up,Context.Ref.keep,Context.known,Context.last,truth_exists,truth_pair,truth_or,
      truth,Language.Matrix.add_none,Language.Matrix.add_some,exists_equal,sumSet,tagged,tag]
  unique := (Values.sum_realizes (m := m) P).unique

theorem restrict_realizes {R : BRel m} {r : Binary P} (rd : Reads R r) :
    Realizes (f := Context.Term.Restriction R) (Context.Term.restrictionCheck R)
      (restrictValue r) where
  eval := by
    intro Δ D a b d A B Z v
    unfold Reads at rd
    simp only [Context.Term.restrictionCheck,Context.Bounded.code,
      cert_fromBounded _ (infinite m),Context.Ref.subset,Context.Bounded.and,
      Context.Ref.ball,Context.Bounded.iff,Context.Bounded.congr,Context.Bounded.imp,
      Context.Ref.inside,rd,Context.Ref.up,Context.last,Language.Matrix.subset,
      truth_imp,truth,Language.Matrix.add_none,Language.Matrix.add_some]
    rfl
  unique := (Values.restrict_realizes rd).unique

theorem maximum_realizes (P : Type) [Preorder P] [Nonempty P] :
    Realizes (m := m) maxCheck (maxValue (P := P)) where
  eval := by
    intro Δ D a b d A B Z v
    simp only [maxCheck,Context.Bounded.code,cert_fromBounded _ (infinite m),
      Context.Bounded.or,Context.Bounded.and,Context.Bounded.neg,Context.Ref.inside,
      Context.Ref.eq,truth_or,truth,maxValue]
  unique := (Values.maximum_realizes (m := m) P).unique

end Continuum.FiniteHeight.Raised
end
