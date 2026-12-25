import Continuum.SetGraph
import Continuum.Endpoint

/-! # The six claims with all witnesses quantified in the Boolean universe -/

noncomputable section
namespace Continuum.FiniteHeight.Tower.Full
open Value SmallName BooleanTest Iteration.Final StationaryName

variable {P : Type} [Preorder P] [Nonempty P] {p : P} {n : ℕ}

def every {I : Type} (A : Coordinates P I) (F : (I → Value P) → Value P) :=
  (A.existsRel fun x => (F x)ᶜ)ᶜ

theorem every_eq {I : Type} (A : Coordinates P I) (F : (I → Value P) → Value P) :
    every A F = ⨅ x, F x := by
  simp only [every,Coordinates.existsRel_eq,compl_iSup,compl_compl]

/-- A bit is a subset of the singleton {0}. -/
def one (P : Type) [Preorder P] [Nonempty P] : Coordinates P Unit :=
  ⟨fun _ => (Coordinates.nat P).point 0,fun {_ _ _} _ => Subsingleton.elim ..⟩

def someBit (F : Value P → Value P) := (one P).existsRel fun f => F (f ())
def eachBit (F : Value P → Value P) := every (one P) fun f => F (f ())

theorem someBit_eq (F : Value P → Value P) : someBit F = ⨆ b, F b := by
  rw [someBit,Coordinates.existsRel_eq]
  exact le_antisymm (iSup_le fun _ => le_iSup _ _)
    (iSup_le fun b => le_iSup_of_le (fun _ => b) le_rfl)

theorem eachBit_eq (F : Value P → Value P) : eachBit F = ⨅ b, F b := by
  rw [eachBit,every_eq]
  exact le_antisymm (le_iInf fun b => iInf_le_of_le (fun _ => b) le_rfl)
    (le_iInf fun _ => iInf_le _ _)

def lower (P : Type) [Preorder P] [Nonempty P] (m : ℕ) :=
  ((points P m).binary (Coordinates.nat P) fun Y =>
    ((Coordinates.nat P).existsRel fun x =>
      ⨅ i, (⨅ k, reads (x k) (lit (Y i k)))ᶜ)ᶜ)ᶜ

theorem lower_eq (P : Type) [Preorder P] [Nonempty P] (m : ℕ) :
    lower P m = ⨅ Y : Points m → ℕ → Value P, ⨆ x : ℕ → Value P,
      ⨅ i, (⨅ k, reads (x k) (lit (Y i k)))ᶜ := by
  rw [lower,Coordinates.binary_eq,compl_iSup]
  apply iInf_congr
  intro Y
  rw [compl_compl,Coordinates.existsRel_eq]

def assertions (P : Type) [Preorder P] [Nonempty P] (n : ℕ) :=
  let A := points P (n+1)
  lower P (n+1) ⊓
  ((⨅ j, A.existsRel fun Y => someBit fun d => graph P j Y d) ⊓
  ((every A fun Y => ⨆ j, someBit fun d => graph P j Y d) ⊓
  ((⨅ j, every A fun Y => every A fun Z => eachBit fun d => eachBit fun e =>
    (graph P j Y d ⊓ graph P j Z e)ᶜ ⊔
      ((⨅ i, reads (Y i) (lit (Z i))) ⊓ reads d (lit e))) ⊓
  ((⨅ j, every A fun Y => (graph P j Y ⊤)ᶜ ⊔ stationary Y) ⊓
   (⨅ j, every A fun Y => (graph P j Y ⊥)ᶜ ⊔ (stationary Y)ᶜ)))))

theorem assertions_at (n : ℕ) (p : P) :
    (assertions P n).atCond p ↔
    (∀ Y : Points (n+1) → ℕ → Value P, (⨆ x : ℕ → Value P,
      ⨅ i, (⨅ k, reads (x k) (lit (Y i k)))ᶜ).atCond p) ∧
    (∀ j : Index (n+1), (⨆ Y, ⨆ d, Eval.graph P j Y d).atCond p) ∧
    (∀ Y : Points (n+1) → Value P, (⨆ j, ⨆ d, Eval.graph P j Y d).atCond p) ∧
    (∀ j : Index (n+1), ∀ Y Z d e, ∀ q ≤ p,
      (Eval.graph P j Y d).atCond q → (Eval.graph P j Z e).atCond q →
      (∀ i, Same q (Y i) (Z i)) ∧ Same q d e) ∧
    (∀ j : Index (n+1), ∀ Y, ∀ q ≤ p, (Eval.graph P j Y ⊤).atCond q → StationaryAt Y q) ∧
    (∀ j : Index (n+1), ∀ Y, ∀ q ≤ p, (Eval.graph P j Y ⊥).atCond q →
      ((stationary Y)ᶜ).atCond q) := by
  simp only [assertions,lower_eq,Coordinates.existsRel_eq,someBit_eq,every_eq,eachBit_eq,
    graph_eq,inf_at,all_at,imp_at,and_imp,reads_iff,stationary_iff]


theorem force (h : Clauses n P) : assertions P n = ⊤ := by
  apply top_unique
  intro p _
  rw [assertions_at]
  refine ⟨?_,?_,?_,fun j Y Z d e q _ => h.unique j Y Z d e q,
    fun j Y q _ => h.positive j Y q,?_⟩
  · intro Y
    obtain ⟨x,hx⟩ := h.lower Y
    apply le_cone.mp
    apply le_iSup_of_le x
    apply le_cone.mpr
    apply (all_at ..).mpr
    intro i q _ bad
    exact hx i q (fun k => (reads_iff ..).mp ((all_at ..).mp bad k))
  · intro j
    obtain ⟨Y,d,e⟩ := h.total j
    exact le_cone.mp (le_iSup_of_le Y (le_iSup_of_le d (e.ge.trans' le_top)))
  · intro Y
    obtain ⟨j,d,e⟩ := h.onto Y
    exact le_cone.mp (le_iSup_of_le j (le_iSup_of_le d (e.ge.trans' le_top)))
  · intro j Y q _ g r l a
    obtain ⟨s,k,C,hC,miss⟩ := h.negative j Y q g r l
    have st := (stationary_iff Y).mp a
    obtain ⟨v,u,i,b,c⟩ := (some_at ..).mp (st s k _ (ground hC s)) s le_rfl
    exact miss i c v u b

open BooleanTest.Truth (join neg)

theorem interpreted (h : (assertions Unit n).atCond ()) : Clauses n Unit := by
  obtain ⟨low,total,onto,unique,pos,no⟩ := (assertions_at ..).mp h
  constructor
  · intro Y
    obtain ⟨x,u⟩ := (join _).mp (low Y)
    refine ⟨x,fun i _ a => ?_⟩
    exact (neg _).mp ((all_at ..).mp u i) ((all_at ..).mpr fun k => (reads_iff ..).mpr (a k))
  · intro j
    obtain ⟨Y,t⟩ := (join _).mp (total j)
    obtain ⟨d,v⟩ := (join _).mp t
    exact ⟨Y,d,top_unique fun _ _ => v⟩
  · intro Y
    obtain ⟨j,t⟩ := (join _).mp (onto Y)
    obtain ⟨d,v⟩ := (join _).mp t
    exact ⟨j,d,top_unique fun _ _ => v⟩
  · exact fun j Y Z d e _ => unique j Y Z d e () le_rfl
  · exact fun j Y _ => pos j Y () le_rfl
  · intro j Y _ g _ _
    have bad : ¬ IsStationary (Eval.Truth.points Y) :=
      fun st => (neg _).mp (no j Y () le_rfl g) ((stationary_iff Y).mpr
        ((Eval.Truth.stationary Y).mpr st))
    unfold IsStationary at bad
    push Not at bad
    obtain ⟨C,hC,disj⟩ := bad
    exact ⟨(),le_rfl,C,hC,fun i m _ _ a =>
      (show (Eval.Truth.points Y ∩ C).Nonempty from ⟨i,a,m⟩).ne_empty disj⟩

open Language in
theorem satisfaction (h : 3 ≤ n+2) :
    (assertions Unit n).atCond () ↔
      (Unified.sigma (n+2) h).holds (Rel (Height.At (base (n+2)))) := by
  rw [Eval.Truth.sigma_iff h]
  exact ⟨interpreted,fun a => by rw [force a]; trivial⟩


end Continuum.FiniteHeight.Tower.Full
end
