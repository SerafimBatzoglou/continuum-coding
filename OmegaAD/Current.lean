import OmegaAD.Specialist

/-! The ordinary universe interpretation of the scheduling rule,
including the conversion of a normal relation to a labeled tree. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum Cardinal Value OmegaAD.Tree

theorem read_tree {R : Rel Unit} (h : (Rel.normal R).atCond ()) :
    ∃ A : Ground, A.name Unit = R := by
  simp only [Rel.normal,Rel.typed,Rel.trans,Rel.linear,Rel.project,Rel.extend,Rel.split,
    Rel.hausdorff,all_at,inf_at,imp_at] at h
  obtain ⟨typ,tr,lin,pr,up,sp,ha⟩ := h
  let A : Ground := {
    below := fun a x b y => (R a x b y).atCond ()
    typed := fun t => typ _ _ _ _ () le_rfl t
    trans := fun a b => tr _ _ _ _ _ _ () le_rfl ⟨a,b⟩
    linear := fun a b k => (lin _ _ _ _ _ _ () le_rfl ⟨a,b⟩).1 () le_rfl k
    unique := fun a b => (lin _ _ _ _ _ _ () le_rfl ⟨a,b⟩).2 rfl
    project := by
      intro a b y k m
      obtain ⟨⟨⟩,_,x,v⟩ := (some_at ..).mp (pr a b y () le_rfl ⟨k,m⟩) () le_rfl
      exact ⟨x,v⟩
    extend := by
      intro a b x k m
      obtain ⟨⟨⟩,_,y,v⟩ := (some_at ..).mp (up a x b () le_rfl ⟨k,m⟩) () le_rfl
      exact ⟨y,v⟩
    split := by
      intro a x m n
      obtain ⟨⟨⟩,_,y,v,w⟩ := (some_at ..).mp (sp a x n () le_rfl m) () le_rfl
      exact ⟨y,v,w⟩
    hausdorff := by
      intro c x y k m
      obtain ⟨⟨⟩,_,a,t⟩ := (some_at ..).mp (ha c x y () le_rfl ⟨k,m⟩) () le_rfl
      obtain ⟨⟨⟩,_,i,z,w⟩ := (some_at ..).mp t () le_rfl
      exact ⟨a,i,z,w () le_rfl⟩ }
  refine ⟨A,?_⟩
  funext a x b y
  apply Value.ext
  rintro ⟨⟩
  exact Iff.rfl

variable (e : Table) (T : I → Ground) (R : Rel Unit)

inductive Decision : Option Ground → Prop
| idle : ¬(active e T R).atCond () → Decision none
| use (A : Ground) : A.name Unit = R → (active e T R).atCond () → Decision (some A)

def Ticket : Option Ground → Prop
  | none => True
  | some A => Verified e T A

variable {e T R}
theorem decide_stage (as61 : AS61) (base : FS.GroundCC e T) (R : Rel Unit) :
    ∃ C, Decision e T R C ∧ Ticket e T C := by
  by_cases h : (active e T R).atCond ()
  · obtain ⟨A,rfl⟩ := read_tree h.1
    exact ⟨some A,.use A rfl h,specialist as61 base h⟩
  exact ⟨none,.idle h,trivial⟩

end OmegaAD.Spec
