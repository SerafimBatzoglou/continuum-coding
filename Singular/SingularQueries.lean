import SingularFieldTests
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read

def Must (M x : Z) := ∃ p ∈ M, ∃ k ∈ M, ∃ y ∈ M, Cell M x p k y
def Allow (M x : Z) := (∃ p ∈ M, Flag M x p) ∨ Must M x
def Same (M x y : Z) :=
  ∃ p ∈ M, ∃ k ∈ M, ∃ a ∈ M, ∃ b ∈ M, Cell M x p k a ∧ Cell M y p k b

variable {W : Type 1} {α : Type} {v : Env W α} {a b c : W → Z}

theorem synMust (i : Term v a) (j : Term v b) :
    Built v (fun w => Must (a w) (b w)) := by
  unfold Must
  repeat' first | apply synCell | matrixStep
theorem synAllow (i : Term v a) (j : Term v b) :
    Built v (fun w => Allow (a w) (b w)) := by
  unfold Allow
  repeat' first | apply synMust | apply synFlag | matrixStep
theorem synSame (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => Same (a w) (b w) (c w)) := by
  unfold Same
  repeat' first | apply synCell | matrixStep

variable {M x y : Z} (l : Local K M)
include l
theorem localHt {n : ℕ} (k : N n) : pt k ∈ M :=
  l.down (localCard l _) (memHeight k)

theorem must_iff (h : x ∈ top.val) : Must M x ↔ Need x := by
  constructor
  · rintro ⟨p,_,k,_,y,_,c⟩
    obtain ⟨n,i,u,v,_,_,_,e⟩ := (cell_iff l h).mp c
    exact ⟨n,i,u,v,e.symm⟩
  · rintro ⟨n,i,u,v,e⟩
    exact ⟨_,l.point i.val,_,localHt l u,_,localHt l v,
      (cell_iff l h).mpr ⟨n,i,u,v,rfl,rfl,rfl,e.symm⟩⟩

theorem allow_iff (h : x ∈ top.val) : Allow M x ↔ Allowed x := by
  rw [Allow,must_iff l h]
  constructor
  · rintro (⟨p,m,t⟩|⟨n,i,k,u,e⟩)
    · obtain ⟨i,_,e⟩ := (flag_iff l h m).mp t
      exact ⟨.inl i,e.symm⟩
    · exact ⟨.inr ⟨n,i,k,u⟩,e⟩
  · rintro ⟨i|⟨n,i,k,u⟩,e⟩
    · exact Or.inl ⟨_,l.point i,(flag_iff l h (l.point i)).mpr ⟨i,rfl,e.symm⟩⟩
    · exact Or.inr ⟨n,i,k,u,e⟩

omit l in
theorem samePlace {n m : ℕ} {i : Places n} {j : Places m}
    (e : pt i.val = pt j.val) : n = m :=
  i.property.symm.trans ((congrArg rowOf (pt_inj e)).trans j.property)

theorem same_iff (h : x ∈ top.val) (g : y ∈ top.val) : Same M x y ↔ Answers x y := by
  constructor
  · rintro ⟨p,_,k,_,a,_,b,_,t,r⟩
    obtain ⟨n,i,u,v,rfl,rfl,_,e⟩ := (cell_iff l h).mp t
    obtain ⟨m,j,w,z,d,l',_,f⟩ := (cell_iff l g).mp r
    obtain rfl := samePlace (i := i) (j := j) d
    obtain rfl : i = j := Subtype.ext (pt_inj d)
    obtain rfl := pt_inj l'
    exact ⟨n,i,u,v,z,e.symm,f.symm⟩
  · rintro ⟨n,i,k,a,b,t,r⟩
    exact ⟨_,l.point i.val,_,localHt l k,_,localHt l a,_,localHt l b,
      (cell_iff l h).mpr ⟨n,i,k,a,rfl,rfl,rfl,t.symm⟩,
      (cell_iff l g).mpr ⟨n,i,k,b,rfl,rfl,rfl,r.symm⟩⟩
omit l

def query {P : Z → Z → Z → Z → Prop}
    (s : Built (base Slot) (fun w => P (w .k) (w .b) (w .x) (w .w))) : Matrix Slot :=
  Classical.choose s

theorem queryEval {P : Z → Z → Z → Z → Prop}
    (s : Built (base Slot) (fun w => P (w .k) (w .b) (w .x) (w .w))) (m x y z : Z) :
    Read.run (query s) m x y z ↔ P m x y z :=
  Classical.choose_spec s (slots m x y z)

theorem goodSyntax : Built (base Slot) (fun w => Allow (w .k) (w .b)) :=
  synAllow (Syntax.first _) (Syntax.first _)
theorem needSyntax : Built (base Slot) (fun w => Must (w .k) (w .b)) :=
  synMust (Syntax.first _) (Syntax.first _)
theorem answerSyntax : Built (base Slot) (fun w => Same (w .k) (w .b) (w .x)) :=
  synSame (Syntax.first _) (Syntax.first _) (Syntax.first _)

def good := query (P := fun m x _ _ => Allow m x) goodSyntax
def need := query (P := fun m x _ _ => Must m x) needSyntax
def answer := query (P := fun m x y _ => Same m x y) answerSyntax

end Singular.Rows
end
