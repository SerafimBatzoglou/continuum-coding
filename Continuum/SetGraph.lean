import Continuum.SetTables

/-! # Full set quantification through the finite-height graph -/

noncomputable section
namespace Continuum.FiniteHeight.Tower.Full
open Value SmallName BooleanTest Iteration.Final

variable {P : Type} [Preorder P] [Nonempty P] {m n : ℕ}

def keyTest (y : Points 1 → Value P) :=
  ⨅ l, reads (y l) fun b => BooleanTest.Full.test P (Syntax.mu (tag (l,b)))

theorem keyTest_eq (y : Points 1 → Value P) : keyTest y = selectKey y := by
  simp only [keyTest,selectKey,BooleanTest.Full.test_eq,BooleanTest.Eval.remove_rep]

def certificate (W : Eval.Cells m P) : (t i : ℕ) → i+t=m → Index m → Value P
  | 0, _, _, j => request (i := m) fun k u v => visit W (predicate m (j,k,u,v))
  | t+1, i, _, j => request (i := i) fun k u v b =>
    certificate W t (i+1) (by omega) (between (show i ≤ m by omega) (j,k,u,v,b))

theorem certificate_eq (W : Eval.Cells m P) (t i : ℕ) (e : i+t=m) (j : Index m) :
    certificate W t i e j = Eval.cert W t i e j := by
  induction t generalizing i j with
  | zero =>
    rw [certificate,Eval.cert,request_eq]
    congr 1
    funext k u v b
    exact visit_eq W _ b
  | succ t ih =>
    rw [certificate,Eval.cert,request_eq]
    congr 1
    funext k u v b
    exact ih ..

def marked (Z : Eval.Cells (n+1) P) (j : Index (n+1)) (Y : Points (n+1) → Value P)
    (d : Value P) :=
  ⨅ η, reads (row Y d η) fun b => certificate Z n 1 (Nat.add_comm ..) (bottom (n+1) (j,η,b))

theorem marked_eq (Z : Eval.Cells (n+1) P) (j : Index (n+1)) (Y : Points (n+1) → Value P)
    (d : Value P) : marked Z j Y d = Eval.sides Z j Y d := by
  simp only [marked,Eval.sides,certificate_eq]

def graph (P : Type) [Preorder P] [Nonempty P] (j : Index (n+1)) (Y : Points (n+1) → Value P)
    (d : Value P) : Value P :=
  (points P 1).existsRel fun y => keyTest y ⊓ allCells P (n+1) fun Z =>
    tables y n Z ⊓ marked Z j Y d

theorem graph_eq (P : Type) [Preorder P] [Nonempty P] (j : Index (n+1))
    (Y : Points (n+1) → Value P) (d : Value P) :
    graph P j Y d = Eval.graph P j Y d := by
  apply Value.ext
  intro p
  simp only [graph,Coordinates.existsRel_eq,allCells,Coordinates.ternary_eq,
    keyTest_eq,marked_eq,some_at,inf_at]
  constructor
  · intro h q l
    obtain ⟨r,k,y,sel,g⟩ := h q l
    obtain ⟨s,a,Z,u,b⟩ := g r le_rfl
    obtain ⟨v,c,ok⟩ := supply_dense y Z u s le_rfl
    exact ⟨v,c.trans (a.trans k),y,Value.down _ (c.trans a) sel,Z,ok,Value.down _ c b⟩
  · intro h q l
    obtain ⟨r,k,y,sel,Z,u,b⟩ := h q l
    exact ⟨r,k,y,sel,fun s a => ⟨s,le_rfl,Z,Value.down _ a (tables_of y Z u),Value.down _ a b⟩⟩

end Continuum.FiniteHeight.Tower.Full
end
