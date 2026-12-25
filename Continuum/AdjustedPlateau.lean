import Continuum.ScheduleBlocks

/-! # The closed power comparisons on the scheduled extension over arbitrary ground -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}


open Set

open Fol TableOrder
open Grove (Levels bits moveTree)
open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
variable {m : ℕ}

variable {k : ℕ}

open Iteration.Prescribe (compose_cc)

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt)
open Iteration.Blocks (Coord block digit slot past initial earlier)
open Bottom (Base head)
local notation "λ₁" => height (m+2)
local notation "K₁" => height (m+1)
variable {V : Type}

open Iteration.Blocks (Entries full)
open Iteration.Final (row)
variable [Nonempty P] {L : LabelsAt P V} {t : Rows m P}
    {T : Iteration.Trees (FinalBase m L) (Places m)} {D : Plan T}

namespace Applies

def reals (D : Plan T) : Projection D.Cond (Cohen.AddReals (Index λ₁)) where
  proj p := p.val.base.2
  mono _ _ h := h.1.2
  lift p q l := by
    obtain ⟨r,k,d⟩ := D.initial.lift p (p.val.base.1,q) ⟨le_rfl,l⟩
    exact ⟨r,k,d.2⟩

def real (D : Plan T) (a : Index λ₁) (n : ℕ) :=
  pull (reals D) (cone (SmallName.one a n))

omit [Nonempty P] in
theorem distinct (D : Plan T) (a b : Index λ₁) (ne : a ≠ b) (p : D.Cond) :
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

omit [Nonempty P] in
theorem fresh (h : Applies t T) (s : Scope P m 1) (D : Plan T)
    (Y : Index K₁ → ℕ → Value D.Cond) (p : D.Cond) :
    ∃ q ≤ p, ∃ b, ∀ i r, r ≤ q → ¬ ∀ k, Same r (real D b k) (Y i k) := by
  let H (i : Index K₁) (b : Index λ₁) (r : D.Cond) :=
    ∀ k, Same r (real D b k) (Y i k)
  let S (i) := {r | ∃ b, H i b r}
  have c := (s.last (h D).1).collect (m+1) le_rfl
  obtain ⟨q,l,u,sub,sm,pred⟩ := c.select (infinite _)
    ((mk_ord_toType _).le.trans (height_le _)) S p
  let U := Σ i, ↥(u i)
  choose B good using fun x : U => sub x.1 x.2.property
  obtain ⟨b,w⟩ := (height_reg (m+1)).strict_bound (sm.trans_lt (Order.lt_succ _)) B
  refine ⟨q,l,b,?_⟩
  intro i r d same
  obtain ⟨y,a,z,e,f⟩ := pred i r d ⟨b,same⟩
  let x : U := ⟨i,y,a⟩
  obtain ⟨t,k,n,o,g⟩ := distinct D b (B x) (w x).ne' z
  exact g _ le_rfl ((good x n t (k.trans f)).mpr ((same n t (k.trans e)).mp o))

omit [Nonempty P] in
theorem plateau [Nonempty D.Cond] (h : Applies t T) (s : Scope P m 1)
    {Y : Entries D} (rec : Schedule.Recorded D Y) (j : ℕ) (l : j < m+2) :
    boolean_realize_sentence (_root_.V (Value D.Cond)) (powerEq j (m+2)) = ⊤ := by
  have a := (s.last (h D).1).levels
  have enum : Enumerates D.Cond K₁ λ₁ := ⟨full Y,rec.onto⟩
  rw [powerEq_by j (m+2) (κ := height j) (μ := λ₁)
    (fun y => a.identify (by omega) (DVec.cons y DVec.nil) 0)
    (fun y => a.identify (by omega)
      (DVec.cons y (DVec.cons (ground D.Cond (height j).ord) DVec.nil)) 0)]
  rw [compare_upper (enum.smaller (height_strict.monotone (Nat.le_of_lt_succ l))),
    lower_of_reals (height_infinite j) (real D) (distinct D),inf_top_eq]

end Applies

end Continuum.Preparation.Batch
end
