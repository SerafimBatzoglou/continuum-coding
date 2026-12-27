import SingularBasic
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read
open LevelTree
variable {n : ℕ} {L P i : Z} {T : LevelTree (ht n)}
def Every (r L i : Z) (f : Z → Z → Prop) :=
  ∀ x ∈ r, ∀ k ∈ r, tr i k x ∈ L → f x k
def SomeNode (r L i : Z) (f : Z → Z → Prop) :=
  ∃ x ∈ r, ∃ k ∈ r, tr i k x ∈ L ∧ f x k

theorem Models.every (m : Models L P i T) (f : Z → Z → Prop) :
    Every (heightSet n) L i f ↔ ∀ x : T.Node, f (nodeId x) (pt x.height) := by
  simp only [Every,allPt,m.level]
  exact ⟨fun h x => h _ _ x.mem,fun h x k b => h ⟨x,k,b⟩⟩
theorem Models.some (m : Models L P i T) (f : Z → Z → Prop) :
    SomeNode (heightSet n) L i f ↔ ∃ x : T.Node, f (nodeId x) (pt x.height) := by
  simp only [SomeNode,exPt,m.level]
  exact ⟨fun ⟨x,k,b,a⟩ => ⟨⟨x,k,b⟩,a⟩,fun ⟨x,a⟩ => ⟨_,_,x.mem,a⟩⟩

def Shape (r L P i : Z) :=
  (Every r L i fun x h => ∀ k ∈ r, h ∈ k →
    SomeNode r L i fun y j => Extends P i y x ∧ j = k) ∧
  (Every r L i fun x h => SomeNode r L i fun y j => SomeNode r L i fun z k =>
    Extends P i y x ∧ Extends P i z x ∧ ¬y = z ∧ h ∈ j ∧ j = k ∧
      ∀ t ∈ r, h ∈ t → j = t ∨ j ∈ t)

theorem Models.shape (m : Models L P i T) :
    Shape (heightSet n) L P i ↔ T.Normal ∧ T.Splitting := by
  simp only [Shape,m.every,m.some,allPt,m.le,nodeInj.eq_iff,pt_inj.eq_iff,pt_lt,Normal,Splitting,
    le_iff_eq_or_lt]

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d : W → Z}
    {R : W → Z → Z → Prop}
theorem synEvery (j : Term v a) (u : Term v b) (t : Term v c)
    (h : Built (more (more v)) (fun w => R w.1.1 w.1.2 w.2)) :
    Built v (fun w => Every (a w) (b w) (c w) (R w)) := by
  unfold Every
  apply Syntax.every j
  apply Syntax.every
  · buildMatrix
  apply implies _ h
  repeat' rowStep

theorem synSomeNode (j : Term v a) (u : Term v b) (t : Term v c)
    (h : Built (more (more v)) (fun w => R w.1.1 w.1.2 w.2)) :
    Built v (fun w => SomeNode (a w) (b w) (c w) (R w)) := by
  unfold SomeNode
  apply Syntax.one j
  apply Syntax.one
  · buildMatrix
  apply both _ h
  repeat' rowStep

macro "nodeStep" : tactic =>
  `(tactic| first
    | apply synEvery | apply synSomeNode | apply synExtends | apply synNode
    | apply synCommon | rowStep)

set_option maxHeartbeats 1200000 in
theorem synShape (j : Term v a) (u : Term v b) (t : Term v c) (k : Term v d) :
    Built v (fun w => Shape (a w) (b w) (c w) (d w)) := by
  unfold Shape
  repeat' nodeStep

end Singular.Rows
end
