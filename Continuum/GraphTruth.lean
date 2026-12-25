module

public import Continuum.TableTruth
public import Continuum.TowerMatrix

/-! # Two-valued interpretation of tree names, requests, and the complete graph -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower.Eval.Truth
open Value StationaryName Iteration.Final BooleanTest
open BooleanTest.Truth (join dense)

variable {i n : ℕ} {Z : Bits i Unit}

def tree (h : Proper Z ()) : Tree i where
  level j := {x | (Z 2 x j).atCond ()}
  pred x y := (Z 1 x y).atCond ()
  onto j := (join _).mp (h.onto j)
  disjoint := h.disjoint () le_rfl _ _ _
  typed a := (h.typed () le_rfl _ _ a () le_rfl).choose_spec.2
  trans := h.trans () le_rfl _ _ _
  previous l a := by
    obtain ⟨x,u,v⟩ := (join _).mp (h.previous () le_rfl _ _ _ l a)
    exact ⟨x,⟨u,v⟩,fun y m => h.unique () le_rfl _ _ _ _ m.1 m.2 u v⟩
  linear a b := by
    rcases h.linear () le_rfl _ _ _ a b with e|w
    · exact Or.inr (Or.inl e)
    · exact (w () le_rfl).choose_spec.2.imp_right Or.inr

theorem bits_eq (h : Proper Z ()) : bits (tree h) = Z := by
  funext k u v
  apply Value.ext
  intro q
  change (tree h).bit k u v = true ↔ _
  obtain rfl|rfl|rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rw [LevelTree.bit_zero,h.unary () le_rfl,join,and_comm]
    rfl
  · exact LevelTree.bit_one ..
  · exact LevelTree.bit_two ..

theorem through_check (T : Tree i) : Nonempty (Through (bits T) ()) ↔ T.HasBranch := by
  constructor
  · rintro ⟨b⟩
    let a := b.toBranch (agrees () T)
    choose f hf using fun j => (a.dense j () le_rfl).choose_spec.2
    exact ⟨f,fun j => a.level (hf j),fun _ _ l => a.coherent l (hf _) (hf _) ⟨(),le_rfl,le_rfl⟩⟩
  · exact fun m => ⟨ofBranch (BranchDecisions.of_ground () m)⟩

theorem ask_iff (R : Requests i Unit) :
    (ask R).atCond () ↔ ∃ T : Tree i, (∀ k u v, (R k u v (T.bit k u v)).atCond ()) ∧
      T.HasBranch := by
  rw [ask,dense]
  constructor
  · rintro ⟨Z,h,b,r⟩
    refine ⟨tree h,fun k u v => ?_,(through_check _).mp (by rw [bits_eq h]; exact b)⟩
    have eq : value (Z k u v) = (tree h).bit k u v := by
      conv => lhs; rw [← bits_eq h]
      exact val_const _
    rw [← eq]
    exact (read ..).mp (r k u v)
  · rintro ⟨T,r,b⟩
    refine ⟨bits T,proper T (),(through_check T).mpr b,fun k u v => ?_⟩
    rw [read,bits,val_const]
    exact r k u v

theorem cert_check (W : Tab (n+1)) (t i : ℕ) (e : i+t = n+1) (j : Index (n+1)) :
    (cert (checkTab W) t i e j).atCond () ↔ Cert W t i e j := by
  induction t generalizing i j with
  | zero =>
    simp only [cert,Cert,ask_iff,hit_check,Upper]
  | succ t ih =>
    simp only [cert,Cert,ask_iff,ih]

theorem sides_check (W : Tab (n+1)) (j : Index (n+1)) (Y : Name (base (n+1)) Unit)
    (d : Value Unit) : (sides (checkTab W) j Y d).atCond () ↔ Sides W j (points Y) (value d) := by
  simp only [sides,all_at,read,cert_check,Sides]
  apply forall_congr'
  intro k
  cases k <;> simp only [Iteration.Final.row,string,dig]

theorem graph_iff (j : Index (n+1)) (Y : Name (base (n+1)) Unit) (d : Value Unit) :
    (graph Unit j Y d).atCond () ↔ Graph Syntax.E j (points Y) (value d) := by
  rw [graph,dense]
  constructor
  · rintro ⟨y,k,Z,h,r⟩
    have e := tab_eq (supply_functional h)
    exact ⟨points y,(key _).mp k,tab Z,(supply_check ..).mp (by rw [e]; exact h),
      (sides_check ..).mp (by rw [e]; exact r)⟩
  · rintro ⟨a,k,W,h,r⟩
    let y := fun l => Value.const Unit (l ∈ a)
    exact ⟨y,(key _).mpr k,checkTab W,(supply_check ..).mpr h,(sides_check ..).mpr r⟩

end Continuum.FiniteHeight.Tower.Eval.Truth
end
