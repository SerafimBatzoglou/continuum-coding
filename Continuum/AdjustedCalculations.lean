import Continuum.AdjustedTerms

/-! # Arithmetic of countable ordinals inside the adjusted test -/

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
open SmallName.Compiled (Binary Reads reads_lex sum_type prod_type Operation tripleCtx
  rectangle rectangle_inclusion sumSet tag tagged sum_inclusion agree)
open Hereditary
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}

structure Realizes {f : H → H → H → Prop} (check : Operation f)
    (compute : Obj P → Obj P → Obj P → Value P) : Prop where
  eval : ∀ {Δ : Type 1} {D : Context Δ} {a b d : Δ → H}
    (A : D.Ref a) (B : D.Ref b) (Z : D.Ref d) (v : D.Slot → Obj P),
    val v (check A B Z).formula = compute (v A.slot) (v B.slot) (v Z.slot)
  unique : ∀ {x y z w : Obj P} {p : P},
    (compute x y z).atCond p → (compute x y w).atCond p → (z =ᴮ w).atCond p

variable {f : H → H → H → Prop} {check : Operation f} {compute : Obj P → Obj P → Obj P → Value P}

theorem Realizes.ground_check (r : Realizes check compute) {A B Z : H} (h : f A B Z)
    (p : P) : (compute (liftH P A) (liftH P B) (liftH P Z)).atCond p := by
  let i : tripleCtx.Ref Prod.fst := ⟨some false,fun _ => rfl⟩
  let j : tripleCtx.Ref (fun z => z.2.1) := ⟨some true,fun _ => rfl⟩
  let k : tripleCtx.Ref (fun z => z.2.2) := ⟨none,fun _ => rfl⟩
  have t := cert_ground _ _ (((check i j k).correct (A,B,Z)).mpr h) p
  rw [r.eval i j k] at t
  exact t

theorem Computes.two (r : Realizes check compute)
    (valid : ∀ γ z, f (a γ) (b γ) z ↔ z = d γ)
    {A B Z : H} {s : C.Term a} {t : C.Term b}
    (m : Computes s v (liftH P A) p) (n : Computes t v (liftH P B) p)
    (h : f A B Z) : Computes (s.computeTwo t f check valid) v (liftH P Z) p := by
  refine ⟨liftH_packed _,fun z q l => ?_⟩
  let a' := fun z : Γ × H => a z.1
  let b' := fun z : Γ × H => b z.1
  let A' := ((C.bind id).known a').keep b'
  let B' := ((C.bind id).given a').known b'
  let Z' := ((C.last id).keep a').keep b'
  let w := fun x : Obj P => add (add (add v x) (liftH P A)) (liftH P B)
  simp only [Context.Term.computeTwo]
  rw [((m.down l).up id z.val).use,(((n.down l).up id z.val).keep a' (liftH P A)).use]
  change (val (w z.val) (check A' B' Z').formula).atCond q ↔ _
  have g := r.ground_check h q
  constructor
  · rw [r.eval A' B' Z']
    exact fun u => r.unique u g
  · intro e
    have t : (val (w (liftH P Z)) (check A' B' Z').formula).atCond q := by
      rw [r.eval A' B' Z']; exact g
    refine cert_subst _ t ?_
    rintro (_|(_|(_|i)))
    · exact eq_refl _ _
    · exact eq_refl _ _
    · exact eq_flip e
    · exact eq_refl _ _

theorem product_realizes (P : Type) [Preorder P] [Nonempty P] :
    Realizes (f := Context.Term.Product) Context.Term.productCheck (rectangle (P := P)) where
  eval := by
    intro Δ D a b d A B Z v
    simp only [val,Context.Term.productCheck,Context.Bounded.code,cert_fromBounded _ (infinite 2),
      Context.Ref.bex,Context.Bounded.and,Context.Ref.ball,Context.Ref.pair,Context.Ref.up,
      Context.last,truth_exists,truth_pair,truth,Language.Matrix.add_none,Language.Matrix.add_some,
      exists_equal,rectangle]
  unique := by
    intro A B Z W p m n
    exact (Internal.eq_iff ..).mpr fun _ _ l => ⟨rectangle_inclusion m n l,rectangle_inclusion n m l⟩

theorem sum_realizes (P : Type) [Preorder P] [Nonempty P] :
    Realizes (f := fun x y => Tagged.SumTest x y (nat 0) (nat 1)) Tagged.check (sumSet (P := P)) where
  eval := by
    intro Δ D a b d A B Z v
    apply Value.ext
    intro p
    simp only [Tagged.check]
    rw [(numeral_value v 0 p).use,
      (numeral_value (C := D.given (fun _ => nat 0)) (add v (ground P (0 : ℕ))) 1 p).use]
    simp only [val,Tagged.raw,Context.Bounded.code,cert_fromBounded _ (infinite 2),
      Context.Ref.bex,Context.Bounded.and,Context.Bounded.or,Context.Ref.ball,Context.Ref.pair,
      Context.Ref.up,Context.Ref.keep,Context.known,Context.last,truth_exists,truth_pair,truth_or,
      truth,Language.Matrix.add_none,Language.Matrix.add_some,exists_equal,sumSet,tagged,tag]
  unique := by
    intro A B Z W p m n
    exact (Internal.eq_iff ..).mpr fun _ _ l => ⟨sum_inclusion m n l,sum_inclusion n m l⟩

open Ordinal
variable {o w : Γ → Ordinal.{0}} {s : ∀ γ, (o γ).card ≤ ℵ_ 2}
    {j : ∀ γ, (w γ).card ≤ ℵ_ 2} {S : C.Term (fun γ => ord (o γ) (s γ))}
    {T : C.Term (fun γ => ord (w γ) (j γ))} {m n : Ordinal.{0}}

theorem Computes.addOrd {k : ∀ γ, (o γ + w γ).card ≤ ℵ_ 2}
    (l : m.card ≤ ℵ_ 2) (r : n.card ≤ ℵ_ 2) (sz : (m+n).card ≤ ℵ_ 2)
    (h : Computes S v (ground P m) p) (g : Computes T v (ground P n) p) :
    Computes (Tagged.add o w (s := s) (t := j) (u := k) S T) v (ground P (m+n)) p := by
  have a := h.replace (liftH_packed _) (eq_flip (liftH_ord m l p))
  have b := g.replace (liftH_packed _) (eq_flip (liftH_ord n r p))
  apply Computes.replace _ (Packed.ground_packed (infinite 2) _ (sz.trans old_le)) (liftH_ord _ sz p)
  unfold Tagged.add
  apply Computes.typeOf (reads_lex P) _ _ (sum_type l r sz)
  exact Computes.two (sum_realizes P) _ a b
    ((Tagged.sum_iff (Segment.standard m l) (Segment.standard n r) _).mpr rfl)

theorem Computes.mulOrd {k : ∀ γ, (o γ * w γ).card ≤ ℵ_ 2}
    (l : m.card ≤ ℵ_ 2) (r : n.card ≤ ℵ_ 2) (sz : (m*n).card ≤ ℵ_ 2)
    (h : Computes S v (ground P m) p) (g : Computes T v (ground P n) p) :
    Computes (Context.Term.ordMul o w (s := s) (t := j) (u := k) S T) v (ground P (m*n)) p := by
  have a := h.replace (liftH_packed _) (eq_flip (liftH_ord m l p))
  have b := g.replace (liftH_packed _) (eq_flip (liftH_ord n r p))
  apply Computes.replace _ (Packed.ground_packed (infinite 2) _ (sz.trans old_le)) (liftH_ord _ sz p)
  unfold Context.Term.ordMul
  apply Computes.typeOf (reads_lex P) _ _ (prod_type l r sz)
  unfold Context.Term.product
  apply Computes.two (product_realizes P) _ b a
  let A := Segment.standard m l
  let B := Segment.standard n r
  exact ⟨fun z => (B.rectangle_mem A z).mp,fun x hx y hy =>
    ⟨_,(B.rectangle_mem A _).mpr ⟨x,hx,y,hy,rfl⟩,rfl⟩⟩

section
variable {i k : Γ → ℕ} {x : C.Term (fun γ => nat (i γ))} {y : C.Term (fun γ => nat (k γ))}
    {l r : ℕ}

theorem Computes.plus (h : Computes x v (ground P l) p) (g : Computes y v (ground P r) p) :
    Computes (x.plus y) v (ground P (l+r : ℕ)) p := by
  rw [Nat.cast_add]
  unfold Context.Term.plus
  apply Computes.congr
  apply Computes.addOrd (Context.Term.cardNat l) (Context.Term.cardNat r) _ h g
  rw [← Nat.cast_add]
  exact Context.Term.cardNat _

theorem Computes.times (h : Computes x v (ground P l) p) (g : Computes y v (ground P r) p) :
    Computes (x.times y) v (ground P (l*r : ℕ)) p := by
  rw [Ordinal.natCast_mul]
  unfold Context.Term.times
  apply Computes.congr
  apply Computes.mulOrd (Context.Term.cardNat l) (Context.Term.cardNat r) _ h g
  rw [← Ordinal.natCast_mul]
  exact Context.Term.cardNat _

end
end Continuum.Adjusted.Compiled
end
