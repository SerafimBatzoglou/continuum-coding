import SingularRowCode
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read
open LevelTree
variable {W : Type 1} {α : Type} {v : Env W α} {a b c d : W → Z}

theorem synTr (j : Term v a) (u : Term v b) (t : Term v c) (k : Term v d) :
    Built v (fun w => tr (a w) (b w) (c w) ∈ d w) := by
  have h : Built v (fun w => ∃ p ∈ d w, ∃ q ∈ p, ∃ r ∈ q, r = pr (a w) (b w) ∧ p = pr r (c w)) := by
    buildMatrix
  obtain ⟨f,e⟩ := h
  refine ⟨f,fun w => (e w).trans ?_⟩
  constructor
  · rintro ⟨p,m,q,_,r,_,rfl,rfl⟩
    exact m
  · intro h
    exact ⟨_,h,{pr (a w) (b w)},by simp [tr,pr,ZFSet.pair],_,by simp,rfl,rfl⟩

theorem synLabel (j : Term v a) (u : Term v b) (t : Term v c) :
    Built v (fun w => Label (a w) (b w) (c w)) := by
  unfold Label
  repeat' first | apply synPlace | apply synNum | matrixStep

macro "rowStep" : tactic =>
  `(tactic| first | apply synLabel | apply synTr | apply synFits | matrixStep)

def Basic (r L P i : Z) :=
  (∀ k ∈ r, ∃ x ∈ r, tr i k x ∈ L) ∧
  (∀ k ∈ r, ∀ l ∈ r, ∀ x ∈ r, tr i k x ∈ L → tr i l x ∈ L → k = l) ∧
  (∀ x ∈ r, ∀ y ∈ r, tr i x y ∈ P →
    ∃ k ∈ r, ∃ l ∈ r, tr i k x ∈ L ∧ tr i l y ∈ L ∧ k ∈ l) ∧
  (∀ x ∈ r, ∀ y ∈ r, ∀ z ∈ r, tr i x y ∈ P → tr i y z ∈ P → tr i x z ∈ P) ∧
  (∀ k ∈ r, ∀ l ∈ r, ∀ y ∈ r, k ∈ l → tr i l y ∈ L →
    ∃ x ∈ r, (tr i k x ∈ L ∧ tr i x y ∈ P) ∧
      ∀ z ∈ r, tr i k z ∈ L ∧ tr i z y ∈ P → z = x) ∧
  (∀ x ∈ r, ∀ y ∈ r, ∀ z ∈ r, tr i x z ∈ P → tr i y z ∈ P →
    tr i x y ∈ P ∨ x = y ∨ tr i y x ∈ P)

set_option maxHeartbeats 1500000 in
theorem synBasic (j : Term v a) (u : Term v b) (t : Term v c) (k : Term v d) :
    Built v (fun w => Basic (a w) (b w) (c w) (d w)) := by
  unfold Basic
  repeat' rowStep

variable {n : ℕ} {L P i : Z} {T : LevelTree (ht n)}

structure Models (L P i : Z) (T : LevelTree (ht n)) : Prop where
  level : ∀ k x : N n, tr i (pt k) (pt x) ∈ L ↔ x ∈ T.level k
  pred : ∀ x y : N n, tr i (pt x) (pt y) ∈ P ↔ T.pred x y

theorem basic_iff : Basic (heightSet n) L P i ↔ ∃ T : LevelTree (ht n), Models L P i T := by
  simp only [Basic,allPt,exPt,pt_inj.eq_iff,pt_lt]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    let A (k : N n) := {x : N n | tr i (pt k) (pt x) ∈ L}
    let B (x y : N n) := tr i (pt x) (pt y) ∈ P
    let X : LevelTree (ht n) := ⟨A,B,a,fun {_ _ _} => b _ _ _,
      fun {_ _} => c _ _,fun {_ _ _} => d _ _ _,fun {_ _ _} => e _ _ _,
      fun {_ _ _} => f _ _ _⟩
    exact ⟨X,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  · rintro ⟨X,m⟩
    simp only [m.level,m.pred]
    exact ⟨X.onto,fun _ _ _ => X.disjoint,fun _ _ => X.typed,fun _ _ _ => X.trans,
      fun _ _ _ => X.previous,fun _ _ _ => X.linear⟩

def Extends (P i x y : Z) := x = y ∨ tr i y x ∈ P
def IsNode (r L i x : Z) := ∃ k ∈ r, tr i k x ∈ L
def Common (P i x y : Z) := Extends P i x y ∨ Extends P i y x

theorem synExtends (j : Term v a) (u : Term v b) (t : Term v c) (k : Term v d) :
    Built v (fun w => Extends (a w) (b w) (c w) (d w)) := by
  unfold Extends
  repeat' rowStep
theorem synNode (j : Term v a) (u : Term v b) (t : Term v c) (k : Term v d) :
    Built v (fun w => IsNode (a w) (b w) (c w) (d w)) := by
  unfold IsNode
  repeat' rowStep
theorem synCommon (j : Term v a) (u : Term v b) (t : Term v c) (k : Term v d) :
    Built v (fun w => Common (a w) (b w) (c w) (d w)) :=
  either (synExtends j u t k) (synExtends j u k t)

def nodeId (x : T.Node) := pt x.val

theorem nodeInj : Function.Injective (nodeId (T := T)) := fun _ _ e => Node.ext (pt_inj e)

theorem Models.le (m : Models L P i T) (x y : T.Node) :
    Extends P i (nodeId x) (nodeId y) ↔ x ≤ y := by
  unfold Extends
  rw [nodeInj.eq_iff,nodeId,nodeId,m.pred]
  rfl

theorem Models.common (m : Models L P i T) (x y : T.Node) :
    Common P i (nodeId x) (nodeId y) ↔ Compatible x y := by
  rw [Common,m.le,m.le]
  exact ⟨fun h => h.elim (fun b => ⟨x,le_rfl,b⟩) (fun b => ⟨y,b,le_rfl⟩),
    Node.comparable⟩

theorem Models.node (m : Models L P i T) (x : Z) :
    (x ∈ heightSet n ∧ IsNode (heightSet n) L i x) ↔ ∃ a : T.Node, nodeId a = x := by
  rw [IsNode,exPt]
  constructor
  · rintro ⟨h,k,b⟩
    obtain ⟨u,rfl⟩ := pt_onto (μ := ht n) h
    exact ⟨⟨u,k,(m.level _ _).mp b⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨memHeight _,a.height,(m.level _ _).mpr a.mem⟩

end Singular.Rows
end
