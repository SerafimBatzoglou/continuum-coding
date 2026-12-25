import Continuum.FloorExact

/-! # The block addresses and the actual bottom program for all finite adjusted heights -/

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

def last (m : ℕ) : Index (height (m+2)) :=
  Index.ofOrd (height (m+1)).ord (ord_strictMono (height_strict (Nat.lt_succ_self _)))

theorem last_eq (m : ℕ) : Index.rank (last m) = (height (m+1)).ord := Index.rank_ofOrd _

def position (m : ℕ) : Option (Index (height (m+1))) ↪ Index (height (m+2)) :=
  let f := Packing.lift (height_strict (Nat.lt_succ_self (m+1))).le
  ⟨fun p => p.elim (last m) f,by
    have ne (i : Index (height (m+1))) : f i ≠ last m := by
      intro e
      have h := congrArg Index.rank e
      rw [show Index.rank (f i) = Index.rank i from Packing.lift_eq _ _,last_eq] at h
      exact (Index.rank_lt i).ne h
    rintro (_|i) (_|j) e
    · rfl
    · exact (ne j e.symm).elim
    · exact (ne i e).elim
    exact congrArg some (f.injective e)⟩

def bottom (m : ℕ) :
    Index (height (m+2)) × Option (Index (height (m+1))) × Bool ↪ Index (height (m+2)) :=
  let f := Function.Embedding.prodMap (Function.Embedding.refl (Index (height (m+2))))
    (Function.Embedding.prodMap (position m) (Function.Embedding.refl Bool))
  f.trans ((cell (m+1)).trans (Function.Embedding.subtype _))

abbrev Places (m : ℕ) := Coord (height (m+1)) (height (m+2))

def pairIndex (m : ℕ) : Places m × Bool ↪ Index (height (m+2)) where
  toFun x := bottom m (block x.1,digit x.1,x.2)
  inj' := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    obtain ⟨a,b,c⟩ := Prod.mk.inj ((bottom m).injective h) |>.imp_right Prod.mk.inj
    exact Prod.ext (ofLex.injective (Prod.ext a b)) c

def priorPlan {L : LabelsAt P V} {T : Iteration.Trees (Base L X) I} [LinearOrder I]
    (D : Plan T) := compose D.initial (head L X)

theorem program_at {κ : Cardinal.{0}} (e : κ = FiniteHeight.base 1)
    (B : J → Levels P (height 0) κ) (E : Grove.Node (height 0) κ ↪ Index κ)
    (g : ∀ j, Grove.Tree (B j)) (c : Grove.ProductCC B) (d : NoLists P)
    (s : Pools P (height 0) (width 0) κ)
    [LinearOrder I] (pick : I × Bool ↪ J) (L : LabelsAt P V) (X : Type) :
    ∃ T : Iteration.Trees (Base L X) I, ∀ D : Plan T,
      (priorPlan D).QuotientCC κ ∧
      ∀ i b, Grove.Exact (moveTree (priorPlan D) (B (pick (i,b)))) (lit (D.sideValue i) b) := by
  subst κ
  let F : Floor.Family P J := ⟨B,E,g,c,d,s⟩
  exact ⟨Floor.program F L X pick,fun D => ⟨Floor.quotient D,Floor.exact D⟩⟩

abbrev FinalBase (m : ℕ) (L : LabelsAt P V) := Base L (Index (height (m+2)) × ℕ)

def Applies (t : Rows m P) {L : LabelsAt P V} (T : Iteration.Trees (FinalBase m L) (Places m)) :=
  ∀ D : Plan T, (priorPlan D).QuotientCC (height 1) ∧
    ∀ i b, Grove.Exact (moveTree (priorPlan D) (t.B 0 (pairIndex m (i,b)))) (lit (D.sideValue i) b)

theorem Rows.Done.program [Nonempty P] {t : Rows m P} (h : t.Done 0) (L : LabelsAt P V) :
    ∃ T : Iteration.Trees (FinalBase m L) (Places m), Applies t T :=
  program_at Grove.one_eq (t.B 0) (labels 0) h.trees h.cc h.scope.lists
    (h.scope.pool 0 (Nat.zero_le _)) (pairIndex m) L _

end Continuum.Preparation.Batch
end
