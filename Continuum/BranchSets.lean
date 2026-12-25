import Continuum.ChainSets

/-! # All new branches and the carried selection pattern -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Semantics
open Cardinal Set Value SmallName SmallName.Internal LevelTree
open BooleanTest.Game (pick_at)
open BooleanTest.Truth (join)
open FiniteHeight (base Points)
open FiniteHeight.Tower (Row Tab Tree regular choices)
open FiniteHeight.Tower.Eval (Cells checkTab)
variable {P : Type} [Preorder P] [Nonempty P] {p : P}
    {κ θ ρ : Cardinal.{0}} {m i : ℕ} {I R : Type}

open FiniteHeight.Tower Iteration.Final

omit [Nonempty P] in
/-- Select local witnesses on a maximal antichain. Two compatible
decisions must use the very same witness. -/
theorem branch_at (T : LevelTree ρ) :
    (branchValue P T).atCond p ↔ Nonempty (BranchDecisions T p) := by
  constructor
  · intro h
    obtain ⟨U,sub,anti,pred⟩ := antichain {q : P | Nonempty (BranchDecisions T q)}
    let B (a : U) := Classical.choice (show Nonempty (BranchDecisions T a.val) from sub a.property)
    have unique {a b : U} {q r : P} (l : q ≤ a.val) (k : r ≤ b.val) (co : Compatible q r) :
        a = b := by
      obtain ⟨s,u,v⟩ := co
      by_contra n
      exact anti a.property b.property (fun e => n (Subtype.ext e)) ⟨s,u.trans l,v.trans k⟩
    refine ⟨⟨fun i x q => ∃ a : U, q ≤ a.val ∧ (B a).D i x q,?_,?_,?_,?_⟩⟩
    · intro i q l
      obtain ⟨r,k,b⟩ := h q l
      obtain ⟨a,ha,s,e,d⟩ := pred r b
      obtain ⟨t,z,x,w⟩ := (B ⟨a,ha⟩).dense i s d
      exact ⟨t,z.trans (e.trans k),x,⟨a,ha⟩,z.trans d,w⟩
    · rintro _ _ _ ⟨a,_,d⟩
      exact (B a).level d
    · rintro _ _ _ _ _ ⟨a,l,u⟩ ⟨b,k,v⟩ co
      obtain rfl := unique l k co
      exact (B a).unique u v co
    · rintro _ _ _ _ _ _ lt ⟨a,l,u⟩ ⟨b,k,v⟩ co
      obtain rfl := unique l k co
      exact (B a).coherent lt u v co
  · rintro ⟨b⟩ q l
    exact ⟨q,le_rfl,⟨⟨b.D,fun i r d => b.dense i r (d.trans l),b.level,b.unique,b.coherent⟩⟩⟩

def path (P : Type) [Preorder P] [Nonempty P] (T : Tree i) :=
  (Full.points P i).binary (Full.points P i) (Full.branch (Eval.bits T))

theorem path_iff (T : Tree i) :
    (path P T).atCond p ↔ Nonempty (BranchDecisions T p) := by
  rw [path,Coordinates.binary_eq,some_at]
  constructor
  · intro h
    apply (branch_at T).mp
    intro q l
    obtain ⟨r,k,v,b⟩ := h q l
    obtain ⟨d⟩ := (Full.branch_iff ..).mp ⟨v,b⟩
    exact ⟨r,k,⟨d.toBranch (Eval.agrees r T)⟩⟩
  · rintro ⟨d⟩
    obtain ⟨v,b⟩ := (Full.branch_iff ..).mpr ⟨Eval.ofBranch d⟩
    exact fun q l => ⟨q,le_rfl,v,Value.down _ l b⟩

def iffValue (x : Value P) (s : Prop) :=
  reads x (BooleanTest.lit (Value.const P s))

omit [Nonempty P] in
theorem iffValue_iff (x : Value P) (s : Prop) :
    iffValue x s = ⊤ ↔ ∀ p, x.atCond p ↔ s := by
  constructor
  · intro e p
    have z : (iffValue x s).atCond p := by rw [e]; trivial
    exact (reads_iff ..).mp z p le_rfl
  · exact fun h => top_unique fun _ _ => (reads_iff ..).mpr fun p _ => h p


end Continuum.Preparation.Semantics
end
