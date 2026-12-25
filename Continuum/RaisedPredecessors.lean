import Continuum.RaisedBox

/-! # The exact predecessor set in a bounded tuple box -/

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

variable {R S : BRel m} {r : Binary P} {I J : Type}
open SmallName.Compiled (const_and const_neg)

open Packing
open SmallName.Compiled (slot_mem points_eq agree_at)
variable {ρ η : Cardinal.{0}} {X Y : Type} {h : ρ ≤ base (m+1)} {A : Block ρ X}
    {t : Tuple.Scheme h A} {E : Block η Y}


open Continuum.FiniteHeight.Tuple (Scheme Built val)
open Reading (left_val right_val fst_val snd_val and_val or_val lex_val)
variable {Γ : Type 1} {C : Context m Γ} {v : C.Slot → Obj P}
    {f : Γ → X} {g : Γ → Continuum.Index ρ}

namespace Box
variable (s : Box P t E)

def earlier : Reading P t.earlier :=
  s.both.or ((s.both.neg.and s.both.flip.neg).and s.lex)

theorem earlier_ok (x y : Y) :
    s.earlier.val (s.enc.point x) (s.enc.point y) = Value.const P (E.earlier x y) := by
  change s.both.val (s.enc.point x) (s.enc.point y) ⊔
    (((s.both.val (s.enc.point x) (s.enc.point y))ᶜ ⊓
      (s.both.val (s.enc.point y) (s.enc.point x))ᶜ) ⊓ s.lex.val (s.enc.point x) (s.enc.point y)) = _
  rw [s.both_ok,s.both_ok,s.lex_ok,const_neg,const_neg,const_and,const_and,const_or,
    E.earlier_iff,not_lt,not_lt]
  exact congrArg (Value.const P) (propext (or_congr Iff.rfl
    (and_congr ⟨fun a => le_antisymm a.2 a.1,fun e => ⟨e.ge,e.le⟩⟩ Iff.rfl)))

def before (y : Y) := part s.enc (fun x => E.earlier x y)

theorem small_before (y : Y) : Packed (width m) (family (s.before y).point) := by
  have a := size_rank s.size (E.rank y)
  rw [E.rank_eq,Ordinal.card_typein] at a
  exact Packed.of_family (infinite m) _ a (fun x => s.small x.val)

theorem restrict (y : Y) (p : P) :
    (Values.restrictValue s.earlier.val (cube E s.enc (E.peak y))
      (s.enc.point y) (family (s.before y).point)).atCond p := by
  simp only [Values.restrictValue,inf_at,all_at,imp,imp_at]
  constructor
  · intro x q l hx
    apply Value.regular
    intro u k
    obtain ⟨v,d,b,e⟩ := (family_mem ..).mp hx u k
    exact ⟨v,d,mem_subst (eq_flip e) (eq_refl _ _)
      ((cube_mem s.enc (E.peak y) b.val v).mpr (E.predecessor_bounded b.property))⟩
  · intro x q l hx
    refine (agree_at ..).mpr ?_
    intro r k
    constructor
    · intro hr
      apply Value.regular
      intro u a
      obtain ⟨w,d,b,e⟩ := (family_mem ..).mp hr u a
      have h : (s.earlier.val (s.enc.point b.val) (s.enc.point y)).atCond w := by
        rw [earlier_ok]; exact b.property
      exact ⟨w,d,rel_subst s.earlier.reads (eq_flip e) (eq_refl _ _) h⟩
    · intro hr
      apply (family_mem ..).mpr
      intro u a
      obtain ⟨w,d,b,e⟩ := (family_mem ..).mp hx u (a.trans k)
      have h := rel_subst s.earlier.reads e (eq_refl _ _) (Value.down _ (d.trans a) hr)
      change (s.earlier.val (s.enc.point b.val) (s.enc.point y)).atCond w at h
      rw [earlier_ok] at h
      exact ⟨w,d,⟨b.val,h⟩,e⟩

theorem order (y : Y) (p : P) :
    (orderType m s.earlier.val (family (s.before y).point) (pointAt P (E.rank y))).atCond p := by
  rw [at_rank]
  apply family_order_type s.earlier.reads _ (Subrel E.earlier (fun z => E.earlier z y))
    (fun i => s.small i.val) _ (size_rank s.size _) (E.rank_eq y).symm
  intro i j q
  change (s.earlier.val (s.enc.point i.val) (s.enc.point j.val)).atCond q ↔ _
  rw [earlier_ok]
  rfl

end Box

end Continuum.FiniteHeight.Raised
end
