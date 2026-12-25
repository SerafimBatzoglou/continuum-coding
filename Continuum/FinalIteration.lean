module

public import Continuum.IterationSchedule
public import Continuum.NamedExact
public import Continuum.BottomNumbers
public import Continuum.TowerMaps
public import Continuum.CohenReals
public import Continuum.RealNames

/-! # The combined forcing of §10 for every finite height -/

@[expose] public section
noncomputable section
namespace Continuum.Iteration.Final
open Cardinal Set LevelTree BooleanTest Blocks StationaryName
open FiniteHeight (base)
open Exclusion

variable {m : ℕ} {B : Set Mu}

abbrev K (m : ℕ) := base m
abbrev length (m : ℕ) := base (m+1)
abbrev Address (m : ℕ) := Coord (K m) (length m)
abbrev Output (m : ℕ) := Index (length m)
abbrev Bottom (m : ℕ) := Output m → LevelTree ℵ₁
abbrev First (m : ℕ) (z : B × Kappa → Mu → Mu) := Base z (Output m × ℕ)

def pick (m : ℕ) : Address m × Bool ↪ Output m where
  toFun x := FiniteHeight.Tower.bottom m (block x.1,digit x.1,x.2)
  inj' := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    obtain ⟨a,b,c⟩ := Prod.mk.inj ((FiniteHeight.Tower.bottom m).injective h) |>.imp_right
      Prod.mk.inj
    exact Prod.ext (ofLex.injective (Prod.ext a b)) c

theorem regular (m : ℕ) : RegularHeight (length m) := by
  unfold length
  rw [← FiniteHeight.succ]
  have inf := FiniteHeight.Tower.inf m
  exact ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩

theorem regK (hm : 2 ≤ m) : RegularHeight (K m) := by
  cases m with
  | zero => omega
  | succ n => exact regular n

theorem small (hm : 2 ≤ m) (z : B × Kappa → Mu → Mu) :
    #(First m z) ≤ length m := by
  have inf := (regular m).unct.le
  have le : (ℵ_ 2 : Cardinal.{0}) ≤ length m := by
    simpa [FiniteHeight.base,length] using FiniteHeight.mono (show 2 ≤ m+1 by omega)
  exact ListName.prod inf ((Size.finite_forcing _).trans le)
    (ListName.cohen inf (ListName.prod inf (mk_ord_toType _).le (mk_le_aleph0.trans inf))
      (mk_le_aleph0.trans inf))

variable {L : Bottom m} {e : ∀ j, Numbered (L j)} {z : B × Kappa → Mu → Mu}

abbrev Family (z : B × Kappa → Mu → Mu) (e : ∀ j, Numbered (L j)) :=
  groundTrees (First m z) e (pick m)

variable (D : Plan (Family z e))

def add : Projection D.Cond (Cohen.AddReals (Output m)) where
  proj p := p.val.base.2
  mono _ _ l := l.1.2
  lift p s l := by
    obtain ⟨q,qp,h⟩ := D.initial.lift p (p.val.base.1,s) ⟨le_rfl,l⟩
    exact ⟨q,qp,h.2⟩

def real (a : Output m) (n : ℕ) := pull (add D) (Value.cone (SmallName.one a n))

theorem separate (a b : Output m) (ne : a ≠ b) (p : D.Cond) :
    ∃ q ≤ p, ∃ n, (real D a n).atCond q ∧ ((real D b n)ᶜ).atCond q := by
  obtain ⟨t,tp,n,yes,no⟩ := Cohen.separate ((add D).proj p) a b ne
  obtain ⟨q,qp,l⟩ := (add D).lift _ _ tp
  refine ⟨q,qp,n,fun r h => ⟨r,le_rfl,h.trans
    (l.trans ((SmallName.one_le ..).mpr yes))⟩,?_⟩
  intro r rq hit
  obtain ⟨s,sr,k⟩ := hit ((add D).proj r) le_rfl
  have st := sr.trans (((add D).mono rq).trans l)
  have v := st (b,n) (by simp [Cohen.supp,no])
  exact Bool.false_ne_true (Option.some.inj ((v.trans no).symm.trans
    ((SmallName.one_le ..).mp k)))

/-- All assertions here refer to the *same* forcing. A forced branch is
represented by local decisions for the nodes on every level. -/
structure Result (X : Entries D) : Prop where
  ccc : CCC D.Cond
  dense : ∃ d : Set D.Cond, #d ≤ length m ∧ ∀ p, ∃ q ∈ d, q ≤ p
  writes : Writes D X
  digits : ∀ (b : Output m) (k : Option (Index (K m))) (v : Bool) (p : D.Cond),
    Nonempty (BranchDecisions (L (FiniteHeight.Tower.bottom m (b,k,v))) p) ↔
      (if v then bit (full X b) k else (bit (full X b) k)ᶜ).atCond p
  positive : ∀ b p,
    (D.sideValue (slot b none)).atCond p ↔ StationaryAt (full X b) p
  negative : ∀ b p, ((D.sideValue (slot b none))ᶜ).atCond p ↔
    ∀ q ≤ p, ¬ StationaryAt (full X b) q
  tests : {i | ∃ x : Kappa → Real D.Cond, Witness i x} = B
  named : ∀ p : D.Cond, ∀ i, (∃ x : Kappa → Real D.Cond, NamedWitness i x p) ↔ i ∈ B
  distinct : ∀ a b, a ≠ b → ∀ p : D.Cond,
    ∃ q ≤ p, ∃ n, (real D a n).atCond q ∧ ((real D b n)ᶜ).atCond q
  upper : ∀ {ν : Cardinal.{0}} {U : LevelTree ν}, RegularHeight ν → ℵ₁ < ν →
    ∀ {p : D.Cond}, BranchDecisions U p → U.HasBranch

theorem construct (hm : 2 ≤ m) (club : Jech113a)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (pow : length m ^ K m = length m)
    (inj : Function.Injective z) (groups : ∀ i ∉ B, Supplies i (Iteration.tag B) z)
    (indep : Independent ℵ₀ L) (norm : ∀ j, (L j).Normal) (split : ∀ j, (L j).Splitting) :
    ∃ D : Plan (Family z (numbered indep norm split)), ∃ X : Entries D, Result D X := by
  let U := Family z (numbered indep norm split)
  have kn : PairKnaster ℵ₁ (First m z) := Q.pairKnaster.prod Cohen.pairKnaster
  have chain (D : Plan U) : CCC D.Cond := D.combined_ccc kn indep
  have lt : K m < length m := FiniteHeight.strict (Nat.lt_succ_self _)
  obtain ⟨D,X,h⟩ := Blocks.schedule (regular m) (regK hm).unct.le lt pow (small hm z) U chain
  have cc := chain D
  refine ⟨D,X,cc,?_,h,?_,h.tag_iff club (regK hm) cc,h.negative club (regK hm) cc,
    D.independent_exact indep ch inj groups,D.named_exact cc ch inj groups,separate D,?_⟩
  · let f : D.Cond → Code (First m z) (Address m) := fun p => p.val.code
    choose r eq using fun x : range f => x.property
    have ub := (regK hm).unct.trans lt
    have μ : ℵ₁ ≤ length m := succ_aleph0.ge.trans (Order.succ_le_iff.mpr ub)
    have sz := ListName.code_size μ (small hm z) (Blocks.size ub.le lt.le)
    refine ⟨range r,mk_range_le.trans ((mk_set_le _).trans sz),?_⟩
    exact fun p => ⟨_,mem_range_self (⟨f p,mem_range_self p⟩ : range f),
      Raw.equiv (eq ⟨f p,mem_range_self p⟩)⟩
  · intro b k v p
    refine (Plan.branch_iff kn indep split p (slot b k) v).trans ?_
    rw [Plan.selected,h.side]
  · intro ν Y reg high p branch
    exact branch.ground_branch cc reg high

end Continuum.Iteration.Final
end
