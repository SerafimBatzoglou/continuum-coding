module

public import Continuum.NameLaws
public import Mathlib.Order.CompleteBooleanAlgebra

/-! # The complete Boolean algebra of regular downward closed truth sets -/

@[expose] public section
namespace Continuum
open SmallName

variable {P : Type} [Preorder P]

structure Value (P : Type) [Preorder P] where
  atCond : P → Prop
  down : ∀ {q p}, q ≤ p → atCond p → atCond q
  regular : ∀ {p}, dense p atCond → atCond p

namespace Value

theorem ext {x y : Value P} (h : ∀ p, x.atCond p ↔ y.atCond p) : x = y := by
  cases x
  cases y
  congr
  exact funext fun p => propext (h p)

def close (F : P → Prop) : Value P where
  atCond p := dense p F
  down l h q le := h q (le.trans l)
  regular h q le := by
    obtain ⟨r,rq,d⟩ := h q le
    obtain ⟨s,sr,t⟩ := d r le_rfl
    exact ⟨_,sr.trans rq,t⟩

def no (x : Value P) : Value P where
  atCond p := ∀ q ≤ p, ¬ x.atCond q
  down h e q le := e q (le.trans h)
  regular h q le xq := by
    obtain ⟨r,rq,g⟩ := h q le
    exact g r le_rfl (x.down rq xq)

def both (x y : Value P) : Value P where
  atCond p := x.atCond p ∧ y.atCond p
  down h e := ⟨x.down h e.1,y.down h e.2⟩
  regular h :=
    ⟨x.regular (fun q le => (h q le).imp fun _ e => ⟨e.1,e.2.1⟩),
     y.regular (fun q le => (h q le).imp fun _ e => ⟨e.1,e.2.2⟩)⟩

def const (P : Type) [Preorder P] (b : Prop) : Value P where
  atCond _ := b
  down _ h := h
  regular {p} h := (h p le_rfl).choose_spec.2

theorem casesAt (x : Value P) (p : P) : ∃ q ≤ p, x.atCond q ∨ x.no.atCond q := by
  by_cases h : ∃ q ≤ p, x.atCond q
  · obtain ⟨q,le,t⟩ := h
    exact ⟨q,le,.inl t⟩
  · exact ⟨p,le_rfl,.inr fun q le t => h ⟨q,le,t⟩⟩

instance algebra : CompleteBooleanAlgebra (Value P) where
  le x y := ∀ p, x.atCond p → y.atCond p
  le_refl _ _ h := h
  le_trans _ _ _ u v p h := v p (u p h)
  le_antisymm _ _ u v := ext fun p => ⟨u p,v p⟩
  inf := both
  sup x y := close fun p => x.atCond p ∨ y.atCond p
  compl := no
  top := const P True
  bot := const P False
  le_sup_left x _ _ h q l := ⟨q,le_rfl,.inl (x.down l h)⟩
  le_sup_right _ y _ h q l := ⟨q,le_rfl,.inr (y.down l h)⟩
  sup_le _ _ z u v _ h := z.regular fun q l => by
    obtain ⟨t,le,a⟩ := h q l
    exact ⟨t,le,a.elim (u t) (v t)⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ u v p h := ⟨u p h,v p h⟩
  le_sup_inf _ y _ _ h q le := by
    obtain ⟨r,rq,x|b⟩ := h.1 q le
    · exact ⟨r,rq,.inl x⟩
    obtain ⟨s,sr,v⟩ := h.2 r (rq.trans le)
    exact ⟨s,sr.trans rq,v.imp_right (fun c => ⟨y.down sr b,c⟩)⟩
  inf_compl_le_bot _ p h := h.2 p le_rfl h.1
  top_le_sup_compl x _ _ q _ := casesAt x q
  le_top _ _ _ := trivial
  bot_le _ _ h := h.elim
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
  sSup S := close fun p => ∃ x ∈ S, x.atCond p
  sInf S := {
    atCond p := ∀ x ∈ S, x.atCond p
    down l h x hx := x.down l (h x hx)
    regular h x hx := x.regular fun q l =>
      (h q l).imp fun _ e => ⟨e.1,e.2 x hx⟩ }
  isLUB_sSup S := by
    constructor
    · intro x hx _ h q le
      exact ⟨q,le_rfl,x,hx,x.down le h⟩
    · intro y upper p h
      apply y.regular
      intro q le
      obtain ⟨r,l,x,hx,g⟩ := h q le
      exact ⟨r,l,upper hx _ g⟩
  isGLB_sInf S := by
    exact ⟨fun x hx _ h => h x hx, fun _ lower p h x hx => lower hx p h⟩

end Value
end Continuum
