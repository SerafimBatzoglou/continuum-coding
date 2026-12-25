module

public import Continuum.LevelTree
public import Continuum.TableChain
public import Continuum.NiceNames

/-! # A ccc system of decisions for a branch through an ω₂-tree yields a branch -/

@[expose] public section
namespace Continuum
open Cardinal Set

variable {ρ τ : Cardinal.{0}}

theorem RegularHeight.strict_bound (h : RegularHeight ρ) {I : Type} (small : #I < ρ)
    (x : I → Index ρ) : ∃ i, ∀ t, x t < i := by
  have nc : ¬ IsCofinal (range x) := by
    intro co
    exact small.not_ge (h.cof_eq.symm.le.trans ((Order.cof_le co).trans mk_range_le))
  unfold IsCofinal at nc
  push Not at nc
  obtain ⟨i,hi⟩ := nc
  exact ⟨i,fun t => hi (x t) (mem_range_self _)⟩

/-- Choose τ intervals (a,f(a)) in order and a single strict upper bound. -/
theorem RegularHeight.intervals (h : RegularHeight ρ) (small : τ < ρ)
    (f : Index ρ → Index ρ) :
    ∃ (a : Index τ → Index ρ) (top : Index ρ),
      (∀ i j, i < j → f (a i) < a j) ∧ ∀ i, f (a i) < top := by
  choose upper high using fun (i : Index τ) (x : ∀ j : Index τ, j < i → Index ρ) =>
    h.strict_bound ((Index.small i).trans small) (fun j => f (x j.val j.property))
  let a := wellFounded_lt.fix (C := fun _ : Index τ => Index ρ) upper
  obtain ⟨top,ht⟩ := h.strict_bound ((mk_ord_toType _).trans_lt small) (fun i => f (a i))
  refine ⟨a,top,?_,ht⟩
  intro i j lt
  have eq : a j = upper j (fun k _ => a k) := WellFounded.fix_eq _ _ _
  rw [eq]
  exact high j _ ⟨i,lt⟩

namespace LevelTree
variable {T : LevelTree ρ}

theorem pred_unique (T : LevelTree ρ) {u v w i : Index ρ}
    (hu : u ∈ T.level i) (hv : v ∈ T.level i) (a : T.pred u w) (b : T.pred v w) : u = v := by
  rcases T.linear a b with p|p|p
  · exact (lt_irrefl _ (T.increasing hu hv p)).elim
  · exact p
  · exact (lt_irrefl _ (T.increasing hv hu p)).elim

/-- An ordered pair of nodes above a split cannot witness a later split
starting higher than the level where the first pair had already diverged. -/
def Separated (T : LevelTree ρ) (i j : Index ρ) (x y : Index ρ) : Prop :=
  ∃ u v w, u ∈ T.level i ∧ v ∈ T.level j ∧ w ∈ T.level j ∧
    T.pred u v ∧ T.pred u w ∧ v ≠ w ∧ T.pred v x ∧ T.pred w y

theorem Separated.no_later {i j i' j' x y : Index ρ} (h : T.Separated i j x y)
    (lt : j < i') (h' : T.Separated i' j' x y) : False := by
  obtain ⟨_,v,w,_,hv,hw,_,_,ne,vx,wy⟩ := h
  obtain ⟨z,_,_,hz,_,_,za,zb,_,ax,byy⟩ := h'
  exact ne (T.pred_unique hv hw
    (T.compare hv hz vx (T.trans za ax) lt) (T.compare hw hz wy (T.trans zb byy) lt))

end LevelTree

variable {P : Type} [Preorder P] {T : LevelTree ρ} {p₀ : P}

/-- Local consequences of deciding nodes of one named branch below p₀. -/
structure BranchDecisions (T : LevelTree ρ) (p₀ : P) where
  D : Index ρ → Index ρ → P → Prop
  dense : ∀ i p, p ≤ p₀ → ∃ q ≤ p, ∃ x, D i x q
  level : ∀ {i x p}, D i x p → x ∈ T.level i
  unique : ∀ {i x y p q}, D i x p → D i y q → Compatible p q → x = y
  coherent : ∀ {i j x y p q}, i < j → D i x p → D j y q → Compatible p q → T.pred x y

namespace BranchDecisions
variable (B : BranchDecisions T p₀)

def possible (i : Index ρ) : Set (Index ρ) := {x | ∃ p, B.D i x p}

theorem countable (ccc : CCC P) (i : Index ρ) : (B.possible i).Countable :=
  ccc.countable_decisions (B.D i) fun _ _ _ _ => B.unique

/-- If the tree is branchless, every condition deciding i has refinements
which disagree on a common higher level. -/
theorem split (no : ¬ T.HasBranch) {i u : Index ρ} {p : P} (le : p ≤ p₀)
    (dec : B.D i u p) :
    ∃ j, i < j ∧ ∃ v w q r, q ≤ p ∧ r ≤ p ∧ B.D j v q ∧ B.D j w r ∧ v ≠ w := by
  by_contra! bad
  have unique (j x y q r) (hq : q ≤ p) (hr : r ≤ p) (dx : B.D j x q)
      (dy : B.D j y r) : x = y := by
    rcases lt_trichotomy i j with lt|rfl|lt
    · exact bad j lt x y q r hq hr dx dy
    · exact (B.unique dx dec ⟨q,le_rfl,hq⟩).trans (B.unique dy dec ⟨r,le_rfl,hr⟩).symm
    · exact T.pred_unique (B.level dx) (B.level dy)
        (B.coherent lt dx dec ⟨q,le_rfl,hq⟩) (B.coherent lt dy dec ⟨r,le_rfl,hr⟩)
  choose q hq f df using fun j => B.dense j p le
  apply no
  refine ⟨f,fun j => B.level (df j),?_⟩
  intro j k lt
  obtain ⟨r,hr,y,dy⟩ := B.dense k _ ((hq j).trans le)
  have e := unique k y (f k) r (q k) (hr.trans (hq j)) (hq k) dy (df k)
  rw [← e]
  exact B.coherent lt (df j) dy ⟨r,hr,le_rfl⟩

theorem unbounded_splits (no : ¬ T.HasBranch) (i : Index ρ) :
    ∃ j, i < j ∧ ∀ k, j < k →
      ∃ x ∈ B.possible k, ∃ y ∈ B.possible k, T.Separated i j x y := by
  obtain ⟨p,le,u,du⟩ := B.dense i p₀ le_rfl
  obtain ⟨j,ij,v,w,q,r,hq,hr,dv,dw,ne⟩ := B.split no le du
  refine ⟨j,ij,?_⟩
  intro k jk
  obtain ⟨s,hs,x,dx⟩ := B.dense k _ (hq.trans le)
  obtain ⟨t,ht,y,dy⟩ := B.dense k _ (hr.trans le)
  exact ⟨x,⟨s,dx⟩,y,⟨t,dy⟩,u,v,w,B.level du,B.level dv,B.level dw,
    B.coherent ij du dv ⟨q,hq,le_rfl⟩,B.coherent ij du dw ⟨r,hr,le_rfl⟩,ne,
    B.coherent jk dv dx ⟨s,hs,le_rfl⟩,B.coherent jk dw dy ⟨t,ht,le_rfl⟩⟩

/-- All split intervals use distinct ordered pairs on a single level. -/
theorem wide (no : ¬ T.HasBranch) (reg : RegularHeight ρ) (small : τ < ρ) :
    ∃ k, τ ≤ #(B.possible k × B.possible k) := by
  choose f _ witness using B.unbounded_splits no
  obtain ⟨a,top,sep,below⟩ := reg.intervals small f
  choose x hx y hy diff using fun i => witness (a i) top (below i)
  let g : Index τ → B.possible top × B.possible top := fun i => (⟨x i,hx i⟩,⟨y i,hy i⟩)
  have strict (i j) (lt : i < j) (e : g i = g j) : False := by
    have ex : x i = x j := congrArg (fun z => z.1.val) e
    have ey : y i = y j := congrArg (fun z => z.2.val) e
    exact (diff i).no_later (sep i j lt) (by rw [ex,ey]; exact diff j)
  have inj : Function.Injective g := by
    intro i j e
    rcases lt_trichotomy i j with lt|eq|lt
    · exact (strict i j lt e).elim
    · exact eq
    · exact (strict j i lt e.symm).elim
  exact ⟨top,(mk_ord_toType _).symm.le.trans (mk_le_of_injective inj)⟩

/-- The tree need not have any chain condition. -/
theorem ground_branch (B : BranchDecisions T p₀) (ccc : CCC P) (reg : RegularHeight ρ)
    (height : ℵ₁ < ρ) : T.HasBranch := by
  by_contra no
  obtain ⟨k,big⟩ := B.wide no reg height
  let _ := (B.countable ccc k).to_subtype
  exact aleph0_lt_aleph_one.not_ge (big.trans mk_le_aleph0)

theorem upper_tree {U : LevelTree (ℵ_ 2)} (B : BranchDecisions U p₀)
    (ccc : CCC P) : U.HasBranch :=
  B.ground_branch ccc regular_kappa (by rw [← succ_mu]; exact Order.lt_succ _)

end BranchDecisions
end Continuum
