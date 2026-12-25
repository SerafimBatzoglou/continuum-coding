import Continuum.NamedTower

/-! # The full finite descent from the adjusted arithmetic in one order -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

open StationaryName
open FiniteHeight (mono strict succ)
open FiniteHeight.Tower (inf regular)
variable {H : Arithmetic (base i) (base (i+1))}
    {U : Stems m (i+1) P} {X : Cells (i+1) P} {W : Cells m P}

/-- The extra chain condition is retained only at the immediately
preceding height. The rest of the tower needs only branch stability. -/
def Boundary (l : i+2 ≤ m) (W : Cells m P) (H : Arithmetic (base i) (base (i+1)))
    (X : Cells (i+1) P) (U : Stems m (i+1) P) :=
  ∃ G : Arithmetic (base (i+1)) (base (i+2)), ∃ Y : Cells (i+2) P, ∃ V : Stems m (i+2) P,
    Built P W G Y V ∧ Table.Decodes X (lowerName Y) ∧
    ∀ j, pathValue (relation G (V j)) = selection (Nat.le_of_succ_le l) H U j ∧
      ∀ p : P, (selection (Nat.le_of_succ_le l) H U j)ᶜ.atCond p → StemCC (V j) p

structure Layer (W : Cells m P) (H : Arithmetic (base i) (base (i+1)))
    (X : Cells (i+1) P) (U : Stems m (i+1) P) : Prop where
  height : i+1 ≤ m
  size : #P ≤ base (m+1)
  closed : ShortClosed (base (i+1)) P
  factor : Factored m P
  current : TreesAt H U
  tower : Built P W H X U
  extra : ∀ l : i+2 ≤ m, Boundary l W H X U

def Reached (m i : ℕ) :=
  ∃ (P : Type) (_ : Preorder P) (W : Cells m P) (H : Arithmetic (base i) (base (i+1)))
    (X : Cells (i+1) P) (U : Stems m (i+1) P), Layer W H X U

theorem reach_top (rules : Fact3) (a : Lower (m+2)) : Reached (m+1) m := by
  let H := arithmetic m (fun j l => a j (Nat.lt_succ_of_lt l))
  obtain ⟨U,X,sz,keep,_,t,d,_⟩ := top_orders rules a
  exact ⟨_,_,X,H,X,U,le_rfl,sz,keep.closed,Factored.start keep.closed keep.cc,
    t,.top t.displayed d,fun l => (by omega)⟩

theorem reach_next (a : Lower (m+1)) (h : Reached m (i+1)) : Reached m i := by
  obtain ⟨P,_,W,H,X,U,z⟩ := h
  have l : i+2 ≤ m := z.height
  let B := arithmetic i (fun j k => a j (by omega))
  let π := Descent.prior l B X U
  let Y := Descent.table l B X U
  let V := Descent.current l B X U
  obtain ⟨_,cl,cc,t⟩ := Descent.steps l B X U z.current z.closed
  have f := z.factor.descend π (Nat.le_of_succ_le l) z.closed cc cl
  have top := z.tower.lift π z.factor.points H.high z.closed cc le_rfl
  have d := Descent.written l B X U
  have sides := Descent.pattern l B X U z.current z.closed
  have spare := Descent.spare l B X U z.current z.closed
  have sz := Descent.size l B X U (a m (Nat.lt_succ_self _)) z.size H
  exact ⟨_,_,pullCells π W,B,Y,V,Nat.le_of_succ_le l,sz,cl,f,t,
    .next l top t.displayed d sides,fun _ =>
      ⟨H,pullCells π X,pullTrees π U,top,d,fun j => ⟨sides j,spare j⟩⟩⟩

theorem reach (rules : Fact3) (a : Lower (m+1)) (l : i+1 ≤ m) : Reached m i := by
  suffices ∀ t i, i+1+t = m → Reached m i from this (m-(i+1)) i (by omega)
  intro t
  induction t with
  | zero =>
    intro i e
    rw [Nat.add_zero] at e
    subst m
    exact reach_top rules a
  | succ t ih =>
    intro i e
    exact reach_next a (ih (i+1) (by omega))

theorem prepare_joint (rules : Fact3) (a : Lower (m+1)) (l : 2 ≤ m) :
    ∃ (P : Type) (_ : Preorder P) (W : Cells m P) (H : Arithmetic (base 0) (base 1))
      (X : Cells 1 P) (U : Stems m 1 P), Layer W H X U ∧ Safe m 1 P ∧
        Boundary l W H X U ∧ AllPoints P ∧
        ∀ j, cert W (m-1) 1 (by omega) j = pathValue (relation H (U j)) := by
  obtain ⟨P,_,W,H,X,U,z⟩ := reach rules a (show 0+1 ≤ m by omega)
  exact ⟨P,_,W,H,X,U,z,z.factor.safe rules a z.height z.closed z.size,z.extra l,
    z.factor.points,z.tower.certificate z.factor.points _⟩

end Continuum.Preparation
end
