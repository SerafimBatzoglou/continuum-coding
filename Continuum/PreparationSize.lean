module

public import Continuum.BranchSelection
public import Continuum.IterationCodes

/-! # Size estimates at a preparation step and nice names for subsets of K -/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set Iteration.ListName

variable {θ ρ κ μ : Cardinal.{0}} {I P : Type} [Preorder P]

def DenseSize (μ : Cardinal.{0}) (P : Type) [Preorder P] :=
  ∃ d : Set P, #d ≤ μ ∧ ∀ p, ∃ q ∈ d, q ≤ p

theorem DenseSize.of_size (size : #P ≤ μ) : DenseSize μ P :=
  ⟨univ,by rwa [mk_univ],fun p => ⟨p,mem_univ _,le_rfl⟩⟩

theorem DenseSize.of_code {V : Type} (size : #V ≤ μ) (f : P → V)
    (same : ∀ p q, f p = f q → p ≤ q) : DenseSize μ P := by
  choose g hg using fun x : range f => x.property
  exact ⟨range g,mk_range_le.trans ((mk_set_le _).trans size),fun p =>
    ⟨_,mem_range_self (⟨f p,mem_range_self p⟩ : range f),same _ _ (hg _)⟩⟩

theorem bounded {V : Type} (inf : ℵ₀ ≤ μ) (pow : μ ^ κ = μ) (size : #V ≤ μ) :
    #{s : Set V // #s ≤ κ} ≤ μ :=
  (mk_bounded_set_le _ _).trans ((power_le_power_right (max_le size inf)).trans_eq pow)

theorem table (reg : RegularHeight ρ) (le : ρ ≤ κ) (eq : Order.succ κ = μ)
    (pow : μ ^ κ = μ) (d : Table.Address ρ → Bool) : #(Table.Cond d) ≤ μ := by
  have l := le.trans ((Order.le_succ _).trans_eq eq)
  have inf := reg.unct.le.trans l
  have adr : #(Table.Address ρ) ≤ μ := (mk_le_of_injective Subtype.val_injective).trans
    ((mk_ord_toType _).le.trans ((Order.succ_le_succ le).trans_eq eq))
  let X := {s : Set (Table.Cell ρ) // #s ≤ κ}
  let Y := {s : Set (Table.Address ρ × Index ρ) // #s ≤ κ}
  have xc : #X ≤ μ := bounded inf pow ((Table.Cond.bound_cells reg).trans l)
  have yc : #Y ≤ μ := bounded inf pow (prod inf adr ((mk_ord_toType _).le.trans l))
  let f (p : Table.Cond d) : Index ρ × X × Y :=
    (p.height,⟨p.ink,p.small.le.trans le⟩,
      ⟨Table.Cond.trace p.support p,(Table.Cond.trace_small reg p.few p).le.trans le⟩)
  have inj : Function.Injective f := by
    intro p q e
    refine Table.Cond.ext (congrArg (fun t => t.2.1.val) e) ?_ (congrArg Prod.fst e)
    have g : Table.Cond.trace p.support p = Table.Cond.trace q.support q :=
      congrArg (fun t => t.2.2.val) e
    ext b x
    have mem (r : Table.Cond d) :
        x ∈ r.visits b ↔ (b,x) ∈ Table.Cond.trace r.support r :=
      ⟨fun h => ⟨⟨x,h⟩,h⟩,fun h => h.2⟩
    rw [mem p,mem q,g]
  exact (mk_le_of_injective inj).trans
    (prod inf ((mk_ord_toType _).le.trans l) (prod inf xc yc))

theorem trees (A : Sealing.Arithmetic θ ρ) (le : ρ ≤ κ) (eq : Order.succ κ = μ)
    (pow : μ ^ κ = μ) (size : #I ≤ μ) : #(Sealing.J A I) ≤ μ := by
  have l := le.trans ((Order.le_succ _).trans_eq eq)
  exact (Sealing.J.size l size).trans ((power_le_power_left
    (aleph0_pos.trans (A.high.unct.trans_le l)).ne' (A.lt.le.trans le)).trans_eq pow)

open LevelTree in
theorem branches (inf : ℵ₀ ≤ ρ) (lt : θ < ρ) (le : ρ ≤ κ) (eq : Order.succ κ = μ)
    (pow : μ ^ κ = μ) (size : #I ≤ μ) (T : I → LevelTree ρ) (B : Set I) :
    DenseSize μ (Product θ T B) := by
  have l := le.trans ((Order.le_succ _).trans_eq eq)
  let f (p : Product θ T B) : {s : Set (I × Index ρ) // #s ≤ κ} :=
    ⟨range fun i : p.supp => (i.val,(p.val i.val).val),
      mk_range_le.trans ((p.small.trans lt).le.trans le)⟩
  apply DenseSize.of_code (bounded (inf.trans l) pow
    (prod (inf.trans l) size ((mk_ord_toType _).le.trans l))) f
  intro p q e
  have g := congrArg Subtype.val e
  have one (i : I) (hi : i ∈ q.supp) : i ∈ p.supp ∧ p.val i ≤ q.val i := by
    have m : (i,(q.val i).val) ∈ (f p).val := by
      rw [g]
      exact mem_range_self (f := fun j : q.supp => (j.val,(q.val j.val).val)) ⟨i,hi⟩
    obtain ⟨j,hj⟩ := m
    obtain ⟨rfl,k⟩ := Prod.mk.inj hj
    exact ⟨j.property,(Node.ext k).le⟩
  exact ⟨fun i h => (one i h).1,fun i h => (one i h).2⟩

/-- Every Boolean value has a small antichain of representatives in
the dense presentation. This bounds the entire type of subset names. -/
theorem names (inf : ℵ₀ ≤ μ) (eq : Order.succ κ = μ) (pow : μ ^ κ = μ)
    (cc : ChainCondition μ P) (size : DenseSize μ P) :
    #(Index κ → Value P) ≤ μ := by
  obtain ⟨d,sz,dense⟩ := size
  choose t sub anti pred using fun v : Value P => antichain {p ∈ d | v.atCond p}
  let f (v : Value P) : {s : Set P // s ⊆ d ∧ #s ≤ κ} :=
    ⟨t v,fun _ m => (sub v m).1,Order.lt_succ_iff.mp ((cc.thin (anti v)).trans_eq eq.symm)⟩
  have le (v w : Value P) (e : f v = f w) : v ≤ w := by
    intro p hp
    apply w.regular
    intro q l
    obtain ⟨r,m,k⟩ := dense q
    obtain ⟨s,hs,z,u,b⟩ := pred v r ⟨m,v.down (k.trans l) hp⟩
    have h : s ∈ t w := (show t v = t w from congrArg Subtype.val e) ▸ hs
    exact ⟨z,u.trans k,w.down b (sub w h).2⟩
  have inj : Function.Injective f := fun _ _ e => le_antisymm (le _ _ e) (le _ _ e.symm)
  have n := (mk_le_of_injective inj).trans ((mk_bounded_subset_le d κ).trans
    ((power_le_power_right (max_le sz inf)).trans_eq pow))
  rw [mk_arrow,lift_id,lift_id,show #(Index κ) = κ from mk_ord_toType _]
  exact (power_le_power_right n).trans_eq pow

end Continuum.Preparation
end
