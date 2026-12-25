import Continuum.TuplePowers
import Continuum.CodeSlots

/-! # Evaluation of tuple ranks on names fixed below one condition -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Tuple Packing
variable {ρ : Cardinal.{0}} {X : Type} {h : ρ ≤ base (m+1)} {A : Block ρ X}
    {t : Scheme h A} {f : Γ → X} {g : Γ → Continuum.Index ρ}

theorem restriction (t : Scheme h A) (u : X) :
    Context.Term.Restriction t.earlier (t.box (A.peak u)) (t.enc u) (t.preds u).bound := by
  exact ⟨fun z hz => ((t.preds_mem u _).mp hz).1,
    fun z hz => by rw [t.preds_mem,and_iff_right hz]⟩

theorem Box.earlier (s : Box P t) : Expressed P t.earlier :=
  s.both.or ((s.both.neg.and s.both.flip.neg).and s.lex)

abbrev pointAt (P : Type) [Preorder P] [Nonempty P] (i : Continuum.Index ρ) :=
  below P ρ.ord i

theorem at_rank (P : Type) [Preorder P] [Nonempty P] (i : Continuum.Index ρ) :
    pointAt P i = ground P (Continuum.Index.rank i) := by
  rw [Continuum.Index.rank,SmallName.Compiled.ordinal_rank]
  rfl

theorem to_lift {s : C.Term a} {i : Continuum.Index ρ} (h : ρ ≤ base (m+1))
    (u : Computes s v (pointAt P i) p) : Computes s v (liftV P (val h i)) p := by
  rw [at_rank] at u
  exact u.replace (liftV_packed _) (eq_flip (liftV_ord _ (sizeOfRank h _) p))

theorem from_lift {s : C.Term a} {i : Continuum.Index ρ}
    (u : Computes s v (liftV P (val h i)) p) : Computes s v (pointAt P i) p := by
  rw [at_rank]
  exact u.replace (Packed.ground_packed (aleph0_le_aleph _) _ (sizeOfRank h _))
    (liftV_ord _ (sizeOfRank h _) p)

structure Evaluated (b : Built C t f) (v : C.Slot → Obj P) (u : X) (p : P) : Prop where
  box : Box P t
  tuple : Computes b.tuple v (liftV P (t.enc u)) p
  peak : Computes b.peak v (liftV P (val h (A.peak u))) p

theorem single (h : ρ ≤ base (m+1)) (inf : ℵ₀ ≤ ρ)
    {s : C.Term (fun γ => val h (g γ))} {i : Continuum.Index ρ}
    (b : Computes s v (pointAt P i) p) :
    Evaluated (Built.one h inf g s) v i p :=
  ⟨Box.atom h inf,to_lift h b,to_lift h b⟩

theorem max_test (h : ρ ≤ base (m+1)) (i j : Continuum.Index ρ) :
    Context.Term.MaxTest (val h i) (val h j) (val h (max i j)) := by
  rcases lt_or_ge i j with l|l
  · exact .inl ⟨(val_mem h i j).mpr l,by rw [max_eq_right l.le]⟩
  · exact .inr ⟨fun e => l.not_gt ((val_mem h i j).mp e),by rw [max_eq_left l]⟩

variable {B : Built C t f} {u : X}

theorem Evaluated.cons (b : Evaluated B v u p) {s : C.Term (fun γ => val h (g γ))}
    {i : Continuum.Index ρ} (r : Computes s v (pointAt P i) p) :
    Evaluated (B.cons g s) v (i,u) p := by
  have a := to_lift h r
  refine ⟨b.box.cons,?_,?_⟩
  · exact (a.pair b.tuple).replace (liftV_packed _) (eq_flip (liftV_pair _ _ p))
  · exact Computes.two (maximum_realizes P)
      (fun γ => (maximum_realizes P).ground_unique (max_test h (g γ) (A.peak (f γ))))
      a b.peak (max_test h i (A.peak u))

theorem Evaluated.rank (b : Evaluated B v u p) : Computes B.rank v (pointAt P (A.rank u)) p := by
  obtain ⟨r,hr⟩ := b.box.earlier
  have g := Computes.two (restrict_realizes hr)
    (fun γ => (restrict_realizes hr).ground_unique (restriction t (f γ)))
    (b.box.power b.peak) b.tuple (restriction t u)
  exact from_lift (h := h) (Computes.typeOf hr (fun γ => t.rank_check (f γ)) g
    ((t.rank_check u _).mpr rfl))

end Continuum.FiniteHeight.Values
end
