import Continuum.SealedSets
import Continuum.OneMoreForcing
import Continuum.MatrixValues

/-! # The intermediate set assertions at every finite height

The row, inventory and earlier table parameters in a transition are
checked ground witnesses. New objects and challenges use full sets of
tuples. At the last step we include the closed membership sentence.
-/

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

open FiniteHeight.Tower (topBits lowerBits)
open FiniteHeight

def oldTable (P : Type) [Preorder P] [Nonempty P] (d : Table.Address (base i) → Bool) :=
  ⨆ W : Tab i, ⨅ b, Tower.Full.visit (P := P) (checkTab W) b (d b)

def witness (P : Type) [Preorder P] [Nonempty P] :=
  ⨆ L : Set Kappa → RealCode,
    Value.const P (#(Q L) ≤ ℵ_ 2 ∧ Limits.Knaster (Q L) ∧ #Limits.Task ≤ ℵ_ 2 ∧
      ∀ t a, ∃ b ≤ a, b ∈ Limits.demand L t) ⊓
      (chain ℵ₁ P (Q L) ⊓ ((domain P (Q L)).existsRel (Limits.meetsValue (Limits.demand L)))ᶜ)

theorem witness_of (h : Obstruction P) : witness P = ⊤ := by
  obtain ⟨L,s,k,c,t,u,b⟩ := h
  apply top_unique
  apply le_iSup_of_le L
  rw [top_le_iff,inf_eq_top_iff,inf_eq_top_iff,const_top,chain_iff,Coordinates.existsRel_eq]
  refine ⟨⟨s,k,t,u⟩,c,top_unique ?_⟩
  intro p _ q _ m
  obtain ⟨r,_,f,a⟩ := (some_at ..).mp m q le_rfl
  exact b r f ((Limits.meets_at ..).mp a)

theorem witness_read (h : witness Unit = ⊤) : Obstruction Unit := by
  rw [witness,join_top] at h
  obtain ⟨L,e⟩ := h
  rw [inf_eq_top_iff,inf_eq_top_iff,const_top,chain_iff,Coordinates.existsRel_eq] at e
  obtain ⟨⟨s,k,t,u⟩,c,b⟩ := e
  refine ⟨L,s,k,c,t,u,?_⟩
  intro p f a
  have none := le_cone.mp (le_top.trans b.ge : cone p ≤ _)
  exact none p le_rfl (pick_at f ((Limits.meets_at ..).mpr a))

def stage (h : 3 ≤ m+2) (P : Type) [Preorder P] [Nonempty P] : Stage → Value P
  | .adjust i => powersBelow P i
  | .trees => powers P (m+1) (m+1) ⊓ newTrees P (m+1) m
  | .table => powers P (m+1) (m+1) ⊓
      ⨆ T : Row (m+1) (m+1), family (base m) P T ⊓ newTable P (topBits T)
  | .write i => powers P (m+1) (i+1) ⊓
      ⨆ D : Inventory (m+1) (i+1+1), retained P D ⊓
        (family (base (i+1)) P D.first ⊓ newTable P (lowerBits D.table))
  | .plant i => powers P (m+1) (i+1) ⊓
      ⨆ D : Inventory (m+1) (i+1+1), retained P D ⊓
        (family (base (i+1)) P D.first ⊓
          (oldTable P (lowerBits D.table) ⊓ newTrees P (m+1) i))
  | .choose i => powers P (m+1) (i+1) ⊓
      ⨆ D : Inventory (m+1) (i+1+1), retained P D ⊓ (oldTable P (lowerBits D.table) ⊓
        ⨆ T : Row (m+1) (i+1), family (base i) P T ⊓ selection P D T)
  | .split => powers P (m+1) 1 ⊓
      ⨆ D : Inventory (m+1) 1, retained P D ⊓ (family (base 0) P D.first ⊓
        A.ArrayName.Full.assertion (requested (Tower.key D.table)) P)
  | .finish => Tower.Full.assertions P m ⊓ (witness P ⊓
      Fol.boolean_realize_sentence (_root_.V (Value P)) (overH (m+1) (Unified.sigma (m+2) h)))

theorem old_of {W : Tab i} {d : Table.Address (base i) → Bool}
    (h : ∀ b, Reading P W b (d b)) : oldTable P d = ⊤ := by
  apply top_unique
  apply le_iSup_of_le W
  rw [top_le_iff,forall_top]
  exact fun b => (checked_visit ..).mpr (h b)

theorem old_read {d : Table.Address (base i) → Bool} (h : oldTable Unit d = ⊤) :
    ∃ W, ∀ b, Reading Unit W b (d b) := by
  simpa only [oldTable,join_top,forall_top,checked_visit] using h



theorem stage_of (club : StationaryName.Jech113a) (h : 3 ≤ m+2)
    (s : Stage) (a : s.law m P) : stage h P s = ⊤ := by
  cases s with
  | adjust i =>
    simpa only [stage,powersBelow,forall_top,power_lists] using (show
      ∀ j < i, Enumerates P (base j) (base (j+1)) from a)
  | trees =>
    rw [stage,inf_eq_top_iff,powers_iff]
    exact ⟨a.1,newTrees_of a.2⟩
  | table =>
    obtain ⟨p,T,f,_,t⟩ := a
    rw [stage,inf_eq_top_iff,powers_iff]
    refine ⟨p,top_unique (le_iSup_of_le T ?_)⟩
    rw [top_le_iff,inf_eq_top_iff]
    exact ⟨family_of f,table_forces t⟩
  | write i =>
    obtain ⟨p,D,r,f,_,t⟩ := a
    rw [stage,inf_eq_top_iff,powers_iff]
    refine ⟨p,top_unique (le_iSup_of_le D ?_)⟩
    rw [top_le_iff,inf_eq_top_iff,retained_iff,inf_eq_top_iff]
    exact ⟨r,family_of f,table_forces t⟩
  | plant i =>
    obtain ⟨p,D,r,f,⟨_,v⟩,t⟩ := a
    rw [stage,inf_eq_top_iff,powers_iff]
    refine ⟨p,top_unique (le_iSup_of_le D ?_)⟩
    rw [top_le_iff,inf_eq_top_iff,retained_iff,inf_eq_top_iff,inf_eq_top_iff]
    exact ⟨r,family_of f,old_of v,newTrees_of t⟩
  | choose i =>
    obtain ⟨p,D,r,⟨_,v⟩,T,f,c⟩ := a
    rw [stage,inf_eq_top_iff,powers_iff]
    refine ⟨p,top_unique (le_iSup_of_le D ?_)⟩
    rw [top_le_iff,inf_eq_top_iff,retained_iff,inf_eq_top_iff]
    refine ⟨r,old_of v,top_unique (le_iSup_of_le T ?_)⟩
    rw [top_le_iff,inf_eq_top_iff,selection_iff]
    exact ⟨family_of f,c⟩
  | split =>
    obtain ⟨cl,p,D,r,f,t⟩ := a
    rw [stage,inf_eq_top_iff,powers_iff]
    refine ⟨p,top_unique (le_iSup_of_le D ?_)⟩
    rw [top_le_iff,inf_eq_top_iff,retained_iff,inf_eq_top_iff]
    exact ⟨r,family_of f,A.ArrayName.Full.array_forced cl t⟩
  | finish =>
    obtain ⟨ccc,c,w⟩ := a
    rw [stage,inf_eq_top_iff,inf_eq_top_iff]
    exact ⟨Tower.Full.force c,witness_of w,FiniteHeight.Values.forces_sigma club ccc h c⟩

theorem stage_read (h : 3 ≤ m+2) (s : Stage) (a : stage h Unit s = ⊤) :
    s.law m Unit := by
  cases s <;> simp only [stage,powersBelow,forall_top,power_lists,inf_eq_top_iff,
    powers_iff,join_top,retained_iff,selection_iff,A.ArrayName.Full.array_truth] at a
  · exact a
  · exact ⟨a.1,newTrees_read a.2 a.1.read.low⟩
  · obtain ⟨p,T,f,t⟩ := a
    exact ⟨p,T,family_read (regular _) f,table_read t⟩
  · obtain ⟨p,D,r,f,t⟩ := a
    exact ⟨p,D,r,family_read (regular _) f,table_read t⟩
  · obtain ⟨p,D,r,f,v,t⟩ := a
    exact ⟨p,D,r,family_read (regular _) f,old_read v,newTrees_read t p.read.low⟩
  · obtain ⟨p,D,r,v,T,f,c⟩ := a
    exact ⟨p,D,r,old_read v,T,family_read (regular _) f,c⟩
  · obtain ⟨p,D,r,f,t⟩ := a
    exact ⟨fun _ _ _ => ⟨(),fun _ => le_rfl⟩,p,D,r,family_read (regular _) f,t⟩
  · exact ⟨fun _ _ => Set.to_countable _,Tower.Full.interpreted (by rw [a.1]; trivial),
      witness_read a.2.1⟩


end Continuum.Preparation.Semantics
end
