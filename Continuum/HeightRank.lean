module

public import Continuum.HeightTuple

/-! # A functional existential certificate of the manuscript's tuple rank -/

@[expose] public section
namespace Continuum.FiniteHeight.Tuple
open Language Cardinal Ordinal Packing
variable {height : ℕ}

variable {ρ : Cardinal.{0}} {X : Type} {h : ρ ≤ base (height+1)} {A : Block ρ X}
variable {Γ : Type 1} {C : Context height Γ}

namespace Scheme
variable (t : Scheme h A)

def earlier : BRel height :=
  t.both.or ((t.both.neg.and t.both.flip.neg).and t.lex)

theorem earlier_ok (x y : X) : t.earlier.rel (t.enc x) (t.enc y) ↔ A.earlier x y := by
  change t.both.rel _ _ ∨ (¬ t.both.rel _ _ ∧ ¬ t.both.rel _ _) ∧ t.lex.rel _ _ ↔ _
  rw [t.lex_ok,t.both_ok,t.both_ok,A.earlier_iff,not_lt,not_lt]
  exact or_congr Iff.rfl (and_congr ⟨fun v => le_antisymm v.2 v.1,fun e => ⟨e.ge,e.le⟩⟩ Iff.rfl)

noncomputable def preds (x : X) : Segment height {y // A.earlier y x} :=
  Segment.ofMap (fun y => t.enc y.val) (fun _ _ e => Subtype.ext (t.inj e))
    (by
      have small := sizeOfRank h (A.rank x)
      rw [A.rank_eq,card_typein] at small
      exact small)

theorem preds_mem (x : X) (y : V height) :
    mem y (t.preds x).bound ↔ mem y (t.box (A.peak x)) ∧ t.earlier.rel y (t.enc x) := by
  rw [Segment.member,t.member]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨⟨u.val,A.predecessor_bounded u.property,rfl⟩,(t.earlier_ok _ _).mpr u.property⟩
  · rintro ⟨⟨u,_,rfl⟩,lt⟩
    exact ⟨⟨u,(t.earlier_ok u x).mp lt⟩,rfl⟩

theorem rank_check (x : X) (z : V height) :
    t.earlier.TypeOf (t.preds x).bound z ↔ z = val h (A.rank x) :=
  t.earlier.typeOf_iff (t.preds x) (Subrel A.earlier (fun y => A.earlier y x))
    (fun u v => t.earlier_ok u.val v.val) (A.rank_eq x).symm z

end Scheme

/-- Each coordinate is supplied as a term. The root receives one rank
calculation after concatenation, independent of the nesting of the code. -/
structure Built (C : Context height Γ) (t : Scheme h A) (x : Γ → X) where
  tuple : C.Term (fun γ => t.enc (x γ))
  peak : C.Term (fun γ => val h (A.peak (x γ)))

namespace Built

noncomputable def one (h : ρ ≤ base (height+1)) (inf : ℵ₀ ≤ ρ) (x : Γ → Continuum.Index ρ)
    (u : C.Term (fun γ => val h (x γ))) :
    Built C (atom h inf) x := ⟨u,u⟩

open scoped Classical in
noncomputable def cons {t : Scheme h A} {y : Γ → X}
    (b : Built C t y) (x : Γ → Continuum.Index ρ) (u : C.Term (fun γ => val h (x γ))) :
    Built C t.cons (fun γ => (x γ,y γ)) := by
  refine ⟨u.pair b.tuple,u.maximum b.peak ?_⟩
  intro γ
  change (if _ : mem (val h (x γ)) (val h (A.peak (y γ))) then
      val h (A.peak (y γ)) = val h (max (x γ) (A.peak (y γ))) else
      val h (x γ) = val h (max (x γ) (A.peak (y γ))))
  split
  · next lt => rw [max_eq_right ((val_mem h _ _).mp lt).le]
  · next no => rw [max_eq_left (le_of_not_gt fun lt => no ((val_mem h _ _).mpr lt))]

noncomputable def rank {t : Scheme h A} {x : Γ → X}
    (b : Built C t x) : C.Term (fun γ => val h (A.rank (x γ))) := by
  let box := t.power _ b.peak
  let pred : C.Term (fun γ => (t.preds (x γ)).bound) :=
    box.restrict b.tuple t.earlier fun γ => t.preds_mem (x γ)
  exact pred.typeOf t.earlier fun γ => t.rank_check (x γ)

end Built
end Continuum.FiniteHeight.Tuple
