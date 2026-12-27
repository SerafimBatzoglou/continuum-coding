import SingularWideField
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks
open SingularProduct.Moving (Page mark mark_lt mark_inj history place Prefix Agree)
variable {κ : Cardinal.{0}} {M t x r : Z}

def OnPage (M : Z) (P : Z → Z → Z → Prop) :=
  ∃ t ∈ M, ∃ r ∈ M, ∃ x ∈ M, AllowedPage M t r x ∧ P t r x
def HasCell (M z t r x : Z) := ∃ k ∈ r, ∃ y ∈ r, Cell M z t x k y
def HasFlag (M z : Z) := ∃ i ∈ M, Rows.Flag M z i
def Good (M z : Z) :=
  HasFlag M z ∨ OnPage M fun t r x => Skip M z t x ∨ HasCell M z t r x
def Need (M z : Z) := HasFlag M z ∨ OnPage M fun t r x => HasCell M z t r x
def Answer (M z w : Z) := OnPage M fun t r x =>
  ((∃ i ∈ t, Rows.Flag M z i) ∧ HasCell M w t r x) ∨
  ∃ k ∈ r, ∃ y ∈ r, Cell M z t x k y ∧ (Skip M w t x ∨ ∃ v ∈ r, Cell M w t x k v)

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e : W → Z}
theorem synOn {F : W → Z → Z → Z → Prop} (i : Term v a)
    (h : Built (more (more (more v))) (fun w => F w.1.1.1 w.1.1.2 w.1.2 w.2)) :
    Built v (fun w => OnPage (a w) (F w)) := by
  unfold OnPage
  apply Syntax.one i
  apply Syntax.one
  · buildMatrix
  apply Syntax.one
  · buildMatrix
  apply both _ h
  repeat' first | apply synPage | matrixStep
theorem synHasCell (i : Term v a) (j : Term v b) (k : Term v c) (r : Term v d) (x : Term v e) :
    Built v (fun w => HasCell (a w) (b w) (c w) (d w) (e w)) := by
  unfold HasCell
  repeat' first | apply synCell | matrixStep
theorem synHasFlag (i : Term v a) (j : Term v b) :
    Built v (fun w => HasFlag (a w) (b w)) := by
  unfold HasFlag
  repeat' first | apply Rows.synFlag | matrixStep

macro "quizStep" : tactic => `(tactic| first
  | apply synOn | apply synHasCell | apply synHasFlag | apply synSkip | apply synCell
  | apply Rows.synFlag | matrixStep)

theorem synGood (i : Term v a) (j : Term v b) :
    Built v (fun w => Good (a w) (b w)) := by
  unfold Good
  repeat' quizStep
theorem synNeed (i : Term v a) (j : Term v b) :
    Built v (fun w => Need (a w) (b w)) := by
  unfold Need
  repeat' quizStep
theorem synAnswer (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => Answer (a w) (b w) (c w)) := by
  unfold Answer
  repeat' quizStep

namespace Zone
variable (u : Zone κ) (l : Local κ M) {z w : Z}
def Asked (z : Z) := (∃ j, z = u.address (.flag j)) ∨
  ∃ i k y, z = u.address (.cell i k y)
def Response (z w : Z) := ∃ i : Page κ,
  ((∃ j, pt j ∈ mark i.a ∧ z = u.address (.flag j)) ∧
    ∃ k y, w = u.address (.cell i k y)) ∨
  ∃ k y, z = u.address (.cell i k y) ∧
    (w = u.address (.skip i) ∨ ∃ v, w = u.address (.cell i k v))

theorem below {P : Z → Prop} {a : Cardinal.{0}} :
    (∃ k ∈ a.ord.toZFSet, P k) ↔ ∃ k : I a, P (pt k) := by
  refine ⟨?_,fun ⟨k,h⟩ => ⟨_,pt_in _,h⟩⟩
  rintro ⟨x,m,g⟩
  obtain ⟨k,rfl⟩ := pt_onto m
  exact ⟨k,g⟩

include l u
theorem onPage {P : Z → Z → Z → Prop} :
    OnPage M P ↔ ∃ i : Page κ, P (mark i.a) (sizeOfPage i) (pt i.x) := by
  constructor
  · rintro ⟨t,d,r,b,x,_,f,h⟩
    obtain ⟨i,rfl,rfl,rfl⟩ := (page_iff l d b).mp f
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    have m := inWidth l u.singular i
    have g := inHeight l u.singular i
    exact ⟨_,m,_,g,_,l.down m (pt_in i.x),(page_iff l m g).mpr ⟨i,rfl,rfl,rfl⟩,h⟩

theorem anyFlag (m : z ∈ κ.ord.toZFSet) :
    HasFlag M z ↔ ∃ j, z = u.address (.flag j) := by
  constructor
  · rintro ⟨i,d,f⟩
    obtain ⟨j,rfl⟩ := pt_onto ((l.ord f.1).mp d)
    exact ⟨j,(u.flag l m j).mp f⟩
  · rintro ⟨j,h⟩
    exact ⟨_,l.point j,(u.flag l m j).mpr h⟩

theorem lowFlag (m : z ∈ κ.ord.toZFSet) (i : Page κ) :
    (∃ v ∈ mark i.a, Rows.Flag M z v) ↔ ∃ j, pt j ∈ mark i.a ∧ z = u.address (.flag j) := by
  constructor
  · rintro ⟨v,d,f⟩
    obtain ⟨j,rfl⟩ := pt_onto ((l.ord f.1).mp (l.down (inWidth l u.singular i) d))
    exact ⟨j,d,(u.flag l m j).mp f⟩
  · rintro ⟨j,d,h⟩
    exact ⟨_,d,(u.flag l m j).mpr h⟩

theorem anyCell (m : z ∈ κ.ord.toZFSet) (i : Page κ) :
    HasCell M z (mark i.a) (sizeOfPage i) (pt i.x) ↔ ∃ k y, z = u.address (.cell i k y) := by
  simp only [HasCell,sizeOfPage,below,u.cell l m]

theorem good (m : z ∈ κ.ord.toZFSet) :
    Good M z ↔ ∃ j, z = u.address j := by
  simp only [Good,u.anyFlag l m,u.onPage l,u.skip l m,u.anyCell l m]
  constructor
  · rintro (⟨i,d⟩|⟨i,d|⟨k,y,d⟩⟩)
    · exact ⟨_,d⟩
    · exact ⟨_,d⟩
    · exact ⟨_,d⟩
  · rintro ⟨i|i|⟨i,k,y⟩,d⟩
    · exact Or.inl ⟨_,d⟩
    · exact Or.inr ⟨_,Or.inl d⟩
    · exact Or.inr ⟨_,Or.inr ⟨_,_,d⟩⟩

theorem need (m : z ∈ κ.ord.toZFSet) : Need M z ↔ u.Asked z := by
  simp only [Need,u.anyFlag l m,u.onPage l,u.anyCell l m,Asked]

theorem answer (m : z ∈ κ.ord.toZFSet) (b : w ∈ κ.ord.toZFSet) :
    Answer M z w ↔ u.Response z w := by
  simp only [Answer,u.onPage l,u.lowFlag l m,u.anyCell l b,sizeOfPage,below,
    u.cell l m,u.skip l b,u.cell l b,Response]

end Zone

end Singular.Wide
end
