module

public import Continuum.GraphTruth
public import Continuum.SixClauses
public import Continuum.Unified

/-! # Interpreting the six clauses as satisfaction of the generated sentence

This comparison is entirely in one universe. No preparation, branch
pattern or selection theorem is assumed.
-/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower.Eval.Truth
open Cardinal StationaryName Iteration.Final Value Language Template Syntax
open BooleanTest.Truth (join neg)
variable {n : ℕ} {ρ : Cardinal.{0}}

def flag (d : Bool) := Value.const Unit (d = true)

def name {I : Type} (X : Set I) := fun i => Value.const Unit (i ∈ X)

theorem at_flag (d : Value Unit) : flag (value d) = d :=
  Value.ext fun _ => val_true _

theorem name_eq {I : Type} (y : I → Value Unit) : name (points y) = y := by
  funext i
  exact Value.ext fun _ => Iff.rfl

theorem same_iff (u v : Value Unit) : Same () u v ↔ u = v :=
  ⟨fun h => Value.ext fun _ => h () le_rfl,by rintro rfl; exact fun _ _ => Iff.rfl⟩

theorem stationary (Y : Name ρ Unit) : StationaryAt Y () ↔ IsStationary (points Y) := by
  constructor
  · intro h C g
    exact (join _).mp (h () le_rfl _ (ground g ()))
  · intro h _ _ c g
    exact (join _).mpr (h (club g))

theorem lower_iff (m : ℕ) :
    (∀ Y : Points m → ℕ → Value Unit, ∃ x : ℕ → Value Unit, ∀ i p,
      ¬ ∀ k, Same p (x k) (Y i k)) ↔ base (m+1) ≤ 2 ^ ℵ₀ := by
  rw [← succ,Order.succ_le_iff,← mk_nat,← mk_set,← show #(Points m) = base m from mk_ord_toType _]
  constructor
  · intro h
    by_contra! le
    obtain ⟨e⟩ := (le_def _ _).mp le
    let Y := Function.extend e name (fun _ => name ∅)
    obtain ⟨x,hx⟩ := h Y
    have eq : Y (e (points x)) = name (points x) := e.injective.extend_apply _ _ _
    rw [name_eq] at eq
    exact hx _ () fun k => (same_iff ..).mpr (congrFun eq.symm k)
  · intro large Y
    have miss : ¬ Function.Surjective (points ∘ Y) := fun h =>
      large.not_ge (mk_le_of_surjective h)
    unfold Function.Surjective at miss
    push Not at miss
    obtain ⟨x,hx⟩ := miss
    refine ⟨name x,fun i _ eq => hx i ?_⟩
    change points (Y i) = x
    rw [← show name x = Y i from funext fun k => (same_iff ..).mp (eq k)]
    rfl

theorem matrix_graph (h : 2 ≤ n+1) (j : Index (n+1)) (Y : Name (base (n+1)) Unit)
    (d : Value Unit) :
    (graph Unit j Y d).atCond () ↔
      G (matrix h) (atIndex j).val (asSet (points Y)).val (bit (n+1) (value d)) := by
  rw [graph_iff,Syntax.graph_iff,view_asSet]
  constructor
  · exact fun g => ⟨(asSet _).property,_,rfl,g⟩
  · rintro ⟨_,v,e,g⟩
    rw [bit_inj e]
    exact g

theorem enum_of_clauses (h : 2 ≤ n+1) (a : Clauses n Unit) :
    Nonempty (Enumeration (matrix h)) := by
  choose Y d all using a.total
  have atTop (j) : (graph Unit j (Y j) (d j)).atCond () := by rw [all]; trivial
  have uniq (j) (Z : Name (base (n+1)) Unit) (w : Value Unit)
      (g : (graph Unit j Z w).atCond ()) : Z = Y j ∧ w = d j := by
    obtain ⟨u,v⟩ := a.unique j _ _ _ _ () g (atTop j)
    exact ⟨funext fun k => (same_iff ..).mp (u k),(same_iff ..).mp v⟩
  have tag (j) : value (d j) = true ↔ IsStationary (points (Y j)) := by
    cases e : value (d j) with
    | true =>
      have e' : d j = ⊤ := (at_flag _).symm.trans (by rw [e]; exact Value.ext fun _ => iff_true_intro rfl)
      exact ⟨fun _ => (stationary _).mp (a.positive _ _ () (e' ▸ atTop j)),fun _ => rfl⟩
    | false =>
      have e' : d j = ⊥ := (at_flag _).symm.trans (by rw [e]; exact Value.ext fun _ => iff_false_intro Bool.false_ne_true)
      refine ⟨fun e => (Bool.false_ne_true e).elim,fun st => ?_⟩
      obtain ⟨_,_,C,hC,g⟩ := a.negative j (Y j) () (e' ▸ atTop j) () le_rfl
      obtain ⟨i,m,b⟩ := st hC
      exact ((g i b) () le_rfl m).elim
  refine ⟨⟨fun j => points (Y j),fun j => bit (n+1) (value (d j)),?_,?_,?_,?_⟩⟩
  · intro X
    obtain ⟨b,w,e⟩ := a.onto (name X)
    have r := (uniq b (name X) w (by rw [e]; trivial)).1
    exact ⟨b,congrArg points r.symm⟩
  · intro j x w
    constructor
    · intro g
      obtain ⟨sub,s,rfl,good⟩ := (Syntax.graph_iff h j x w).mp g
      have e := uniq j (name (view x)) (flag s) (graph_iff .. |>.mpr (by
        rw [flag,val_const]; exact good))
      let z : Subsets (top (n+1)) := ⟨x,sub⟩
      have hx : power (n+1) z = points (Y j) := congrArg points e.1
      have hd := congrArg value e.2
      rw [flag,val_const] at hd
      exact ⟨congrArg Subtype.val ((power (n+1)).injective
        (hx.trans ((power (n+1)).apply_symm_apply _).symm)),congrArg (bit _) hd⟩
    · rintro ⟨rfl,rfl⟩
      exact (matrix_graph h j _ _).mp (atTop j)
  · exact fun j => (unit_iff _).symm.trans ((bit_iff _).trans (tag j))
  · intro j
    rw [← tag,← empty_iff,← bit_iff]
    exact ⟨fun z o => o.1 z,fun no => ((bit_cases _).mpr ⟨_,rfl⟩).resolve_right no⟩


theorem clauses_of_enum (h : 2 ≤ n+1) (large : base (n+1+1) ≤ 2 ^ ℵ₀)
    (a : Enumeration (matrix h)) : Clauses n Unit := by
  have eq (j : Index (n+1)) (Y : Name (base (n+1)) Unit) (d : Value Unit) :
      (graph Unit j Y d).atCond () ↔
        points Y = a.values j ∧ bit (n+1) (value d) = a.tags j := by
    rw [matrix_graph h,a.graph]
    exact and_congr_left' (by
      exact ⟨fun e => (power _).symm.injective (Subtype.ext e),fun e => by rw [e]⟩)
  have total (j : Index (n+1)) : ∃ d, graph Unit j (name (a.values j)) d = ⊤ := by
    have g := (a.graph j _ _).mpr ⟨rfl,rfl⟩
    obtain ⟨_,s,e,_⟩ := (Syntax.graph_iff h j _ _).mp g
    refine ⟨flag s,top_unique fun _ _ => (eq ..).mpr ⟨rfl,?_⟩⟩
    rw [flag,val_const]
    exact e.symm
  have pos (j) (Y : Name (base (n+1)) Unit) d (g : (graph Unit j Y d).atCond ()) :
      d.atCond () ↔ IsStationary (points Y) := by
    obtain ⟨e,r⟩ := (eq ..).mp g
    rw [e,← a.bit,← r,← unit_iff,bit_iff,val_true]
  refine ⟨(lower_iff _).mpr large,fun j => ⟨_,total j⟩,?_,?_,?_,?_⟩
  · intro Y
    obtain ⟨j,l⟩ := a.onto (points Y)
    have t := total j
    rw [l,name_eq] at t
    exact ⟨j,t⟩
  · intro j Y Z d e _ g k
    obtain ⟨u,v⟩ := (eq ..).mp g
    obtain ⟨a,b⟩ := (eq ..).mp k
    have s : Y = Z := (name_eq _).symm.trans ((congrArg name (u.trans a.symm)).trans (name_eq _))
    have r : d = e := (at_flag _).symm.trans
      ((congrArg flag (bit_inj (v.trans b.symm))).trans (at_flag _))
    exact ⟨fun i => (same_iff ..).mpr (congrFun s i),(same_iff ..).mpr r⟩
  · exact fun j Y _ g => (stationary _).mpr ((pos j Y _ g).mp trivial)
  · intro j Y _ g _ _
    have bad : ¬ IsStationary (points Y) := fun st => (pos _ _ _ g).mpr st
    unfold IsStationary at bad
    push Not at bad
    obtain ⟨C,c,u⟩ := bad
    exact ⟨(),le_rfl,C,c,fun l m _ _ a => (show (points Y ∩ C).Nonempty from ⟨l,a,m⟩).ne_empty u⟩

theorem sigma_iff (h : 3 ≤ n+2) :
    (Unified.sigma (n+2) h).holds (Rel (Height.At (base (n+2)))) ↔ Clauses n Unit := by
  have h' : 2 ≤ n+1 := by omega
  apply (over_H h (matrix h')).trans
  exact ⟨fun ⟨l,⟨e⟩⟩ => clauses_of_enum h' l e,
    fun a => ⟨(lower_iff _).mp a.lower,enum_of_clauses h' a⟩⟩


end Continuum.FiniteHeight.Tower.Eval.Truth
end
