import SingularSignalDense
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

namespace Stage
open Preparation Sealing BooleanTest
open FiniteHeight (base Points)
open FiniteHeight.Tower.Syntax (first_eq)
open Iteration.Prescribe (compose)
open Iteration.Blocks (Coord block digit slot)

variable {κ τ : Cardinal.{0}} {J : Type}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

open Iteration (Plan Trees)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Blocks (Entries Writes full)
open Iteration.ListName (prod cohen)
open Preparation.Bottom (Base start trees)
variable {G : Arithmetic (base 0) (base 1)}
variable {V X : Type}
    {U : J → Stem (base 1) → Value P}
    {T : TreesAt G U}
    {pin : Coord κ τ × Bool ↪ J} {A : LabelsAt P V}

open Preparation.Batch.Dense
open Iteration.Prescribe (alongMap)
open FiniteHeight.Tower.Eval (Bits)
variable {D : Set R} (d : ∀ x, ∃ y ∈ D, y ≤ x) {m : ℕ} {B : Bits m R}

open SingularProduct (AllReg KeepsCof Model keepsCard keepsCof)
open StationaryName (Name closure_points closure_of_chain)

theorem testDown [Nonempty R] [Nonempty D] (i : Mu) :
    BooleanTest.Eval.test D i = pull (along d) (BooleanTest.Eval.test R i) := by
  rw [← BooleanTest.Eval.remove_rep,← BooleanTest.Eval.remove_rep]
  exact (BooleanTest.ordinalTest_map (F := alongMap (along d)) (surjective d) i).symm

theorem entriesDown {Y : Ix τ → Name κ R} (onto : Function.Surjective Y) :
    Function.Surjective (fun b => fun i => pull (along d) (Y b i)) := by
  intro z
  choose f h using fun i => surjective d (z i)
  obtain ⟨b,rfl⟩ := onto f
  exact ⟨b,funext h⟩

theorem allRegular (cl : ShortClosed ℵ₁ P) (cc : ChainCondition (Order.succ ℵ₁) P)
    (a : π.QuotientCC ℵ₁) : AllReg R := by
  intro μ reg
  have l : ℵ₁ ≤ μ := succ_aleph0.ge.trans (Order.succ_le_iff.mpr reg.unct)
  rcases l.eq_or_lt with e|h
  · subst μ
    exact StationaryName.regular_in reg (closure_points reg π cl a)
  have c : ChainCondition μ R := fun g =>
    (ccAfter cl cc a).many g ((Order.succ_le_iff.mpr h).trans_eq (mk_ord_toType _).symm)
  exact StationaryName.regular_in reg (closure_of_chain reg c)

theorem safe [Nonempty R] (cl : ShortClosed ℵ₁ P) (cc : ChainCondition (Order.succ ℵ₁) P)
    (a : π.QuotientCC ℵ₁) :
    Model R ∧ AllReg R ∧ Collects ℵ₁ R := by
  have h := allRegular cl cc a
  have c : AntichainBound ℵ₁ R := fun _ g => Order.lt_succ_iff.mp ((ccAfter cl cc a).thin g)
  exact ⟨⟨inferInstance,bot_lt_top,SmallName.models _,keepsCard h,keepsCof h⟩,h,c.collects⟩

theorem denseOrder (h : ℵ_ 2 ≤ τ) (l : κ ≤ τ) (sm : #P ≤ τ)
    (v : #V ≤ ℵ_ 2) (x : #X ≤ τ) (F : Plan (trees T A X pin)) :
    DenseSize τ F.Cond := by
  have f := Size.aleph12.trans h
  exact DenseSize.of_code (Iteration.ListName.code_size f (baseSize h sm v x A)
    (Iteration.Blocks.size (aleph0_lt_aleph_one.le.trans f) l))
    (fun t : F.Cond => t.val.code) (fun _ _ e => Iteration.Raw.equiv e)

theorem readPath {F : Plan (trees T A X pin)} {Y : Entries F} (write : Writes F Y)
    (cl : ShortClosed ℵ₁ P) (b : Ix τ) (i : Ix κ) (j : Bool) :
    pathValue (relation G (pullTrees (start F) U (pin (slot b (some i),j)))) =
      lit (full Y b i) j := by
  rw [Bottom.exact ((congrArg (fun ρ => ShortClosed ρ P) first_eq).mpr cl),write.side]
  rfl

theorem readBelow {F : Plan (trees T A X pin)} {Y : Entries F} (write : Writes F Y)
    {H : Set F.Cond} (dense : ∀ x, ∃ y ∈ H, y ≤ x)
    (cl : ShortClosed ℵ₁ P) (b : Ix τ) (i : Ix κ) (j : Bool) :
    pathValue (relation G
      (pullTrees (restrict (start F) dense) U (pin (slot b (some i),j)))) =
        lit (pull (along dense) (full Y b i)) j := by
  rw [← Continuum.Table.pull_lit,← readPath write cl,← pathDown]
  apply congrArg pathValue
  funext k u v
  exact relation_lift (along dense) G (pullTrees (start F) U (pin (slot b (some i),j))) k u v

end Stage
end Singular.Signal
end
