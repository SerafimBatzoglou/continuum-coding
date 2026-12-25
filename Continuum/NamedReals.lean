import Continuum.NamedSchedule

/-! # The Cohen coordinates of the final order and the strict lower bound -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Final (Output K Address length)
open StationaryName
variable {G : Arithmetic (base 0) (base 1)}
    {U : Stems m 1 P} {X : Cells 1 P} {W : Cells m P}

namespace Bottom
open Iteration (Rules ListName choose_names)
open Iteration.Blocks (Entries full slot block digit initial earlier past)
open Iteration.Final (regK row Same)
variable {L : LabelsAt P Addresses} {t : TreesAt G U}
    {D : Plan (Program t L)}

def reals (D : Plan (Program t L)) : Projection D.Cond (Cohen.AddReals (Output m)) where
  proj p := p.val.base.2
  mono _ _ h := h.1.2
  lift p q l := by
    obtain ⟨r,k,d⟩ := D.initial.lift p (p.val.base.1,q) ⟨le_rfl,l⟩
    exact ⟨r,k,d.2⟩

def real (D : Plan (Program t L)) (a : Output m) (n : ℕ) :=
  pull (reals D) (cone (SmallName.one a n))

theorem distinct (D : Plan (Program t L)) (a b : Output m) (ne : a ≠ b) (p : D.Cond) :
    ∃ q ≤ p, ∃ n, (real D a n).atCond q ∧ ((real D b n)ᶜ).atCond q := by
  obtain ⟨t,tp,n,yes,no⟩ := Cohen.separate ((reals D).proj p) a b ne
  obtain ⟨q,qp,l⟩ := (reals D).lift _ _ tp
  refine ⟨q,qp,n,fun r h => ⟨r,le_rfl,h.trans
    (l.trans ((SmallName.one_le ..).mpr yes))⟩,?_⟩
  intro r rq hit
  obtain ⟨s,sr,k⟩ := hit ((reals D).proj r) le_rfl
  have st := sr.trans (((reals D).mono rq).trans l)
  have v := st (b,n) (by simp [Cohen.supp,no])
  exact Bool.false_ne_true (Option.some.inj ((v.trans no).symm.trans
    ((SmallName.one_le ..).mp k)))

theorem fresh (z : Layer W G X U) (D : Plan (Program z.current L))
    (Y : Points m → ℕ → Value D.Cond) :
    ∃ b, ∀ i p, ¬ ∀ k, Same p (real D b k) (Y i k) := by
  let H (i : Points m) (b : Output m) (p : D.Cond) :=
    ∀ k, Same p (real D b k) (Y i k)
  let B (i : Points m) := {b | ∃ p, H i b p}
  have small (i : Points m) : #(B i) ≤ base m := by
    choose p h using fun b : B i => b.property
    have anti (a b : B i) (u : Compatible (p a) (p b)) : a = b := by
      by_contra ne
      obtain ⟨r,k,d⟩ := u
      obtain ⟨s,l,n,w,v⟩ := distinct D a.val b.val (fun e => ne (Subtype.ext e)) r
      exact v s le_rfl ((h b n s (l.trans d)).mpr ((h a n s (l.trans k)).mp w))
    have inj : Function.Injective p := fun a b e => anti a b ⟨p a,le_rfl,e.le⟩
    have eq : #(range p) = #(B i) := by simpa using mk_range_eq_of_injective inj
    rw [← eq]
    apply cap z D
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne co
    exact ne (congrArg p (anti a b co))
  have bound := Delta.union_bound (inf m) (mk_ord_toType _).le small
  obtain ⟨a,g⟩ := (regular m).strict_bound (bound.trans_lt (strict (Nat.lt_succ_self m))) Subtype.val
  exact ⟨a,fun i p h => (lt_irrefl a) (g ⟨a,mem_iUnion.mpr ⟨i,p,h⟩⟩)⟩

end Bottom
end Continuum.Preparation
end
