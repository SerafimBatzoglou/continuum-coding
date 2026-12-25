import Continuum.TwoInputs

/-! # Addition and multiplication computed by the actual order-type terms -/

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

open Ordinal

theorem sum_type {u w : Ordinal.{0}} (l : u.card ≤ ℵ_ 2) (j : w.card ≤ ℵ_ 2)
    (k : (u+w).card ≤ ℵ_ 2) :
    Tagged.order.TypeOf (Tagged.sum (Segment.standard u l) (Segment.standard w j)).bound
      (ord (u+w) k) := by
  apply (Tagged.order.typeOf_ord _
    (Sum.Lex (LT.lt : u.ToType → _ → Prop) (LT.lt : w.ToType → _ → Prop))
    (Tagged.comparison (s := l) (t := j)) _ _).mpr
  rw [type_sum_lex]
  change typeLT u.ToType + typeLT w.ToType = _
  rw [type_toType,type_toType]

theorem prod_type {u w : Ordinal.{0}} (l : u.card ≤ ℵ_ 2) (j : w.card ≤ ℵ_ 2)
    (k : (u*w).card ≤ ℵ_ 2) :
    Tagged.order.TypeOf ((Segment.standard w j).rectangle (Segment.standard u l)).bound
      (ord (u*w) k) := by
  let A := Segment.standard u l
  let B := Segment.standard w j
  let R := (LT.lt : u.ToType → _ → Prop)
  let S := (LT.lt : w.ToType → _ → Prop)
  apply (Tagged.order.typeOf_ord (B.rectangle A) (Prod.Lex S R) ?_ _ _).mpr
  · rw [type_prod_lex]
    change (typeLT u.ToType) * typeLT w.ToType = _
    rw [type_toType,type_toType]
  · rintro ⟨i,j⟩ ⟨k,l⟩
    change (BRel.lt.lex BRel.lt).rel (Hereditary.pair (B.val i) (A.val j))
      (Hereditary.pair (B.val k) (A.val l)) ↔ _
    rw [BRel.lex_pair,B.inj.eq_iff,Prod.lex_def]
    exact or_congr (Segment.standard_mem _ _ _ _)
      (and_congr Iff.rfl (Segment.standard_mem _ _ _ _))

variable {o w : Γ → Ordinal.{0}} {s : ∀ γ, (o γ).card ≤ ℵ_ 2}
    {j : ∀ γ, (w γ).card ≤ ℵ_ 2} {S : C.Term (fun γ => ord (o γ) (s γ))}
    {T : C.Term (fun γ => ord (w γ) (j γ))} {m n : Ordinal.{0}}

theorem Computes.addOrd {k : ∀ γ, (o γ + w γ).card ≤ ℵ_ 2}
    (l : m.card ≤ ℵ_ 2) (r : n.card ≤ ℵ_ 2) (sz : (m+n).card ≤ ℵ_ 2)
    (h : Computes S v (ground P m) p) (g : Computes T v (ground P n) p) :
    Computes (Tagged.add o w (s := s) (t := j) (u := k) S T) v (ground P (m+n)) p := by
  have a := h.replace (liftH_packed _) (eq_flip (liftH_ord m l p))
  have b := g.replace (liftH_packed _) (eq_flip (liftH_ord n r p))
  apply Computes.replace _ (Packed.ground_packed Packing.bk _ sz) (liftH_ord _ sz p)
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
  apply Computes.replace _ (Packed.ground_packed Packing.bk _ sz) (liftH_ord _ sz p)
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

end Compiled

end Continuum.SmallName
end
