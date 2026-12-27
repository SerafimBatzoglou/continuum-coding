import SingularWideCheck
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks
open SingularProduct.Moving (Page mark mark_lt mark_inj history place Prefix Agree)
variable {κ : Cardinal.{0}} {M t x r : Z}

def Clashes (M y z : Z) :=
  OnPage M fun t r x => OnPage M fun w v a =>
    (Skip M y t x ∧ HasCell M z w v a ∧ Prior M t x w a) ∨
    (HasCell M y t r x ∧ HasCell M z w v a ∧ ¬Prior M t x w a ∧ ¬Prior M w a t x)
def Conflict (b : Bool) (M x y z : Z) :=
  Clashes M y z ∨ OnPage M fun t r a =>
    Switch M t a x ∧ ∃ k ∈ r, ∃ v ∈ r, ∃ j ∈ r, ∃ w ∈ r,
      Cell M y t a k v ∧ Cell M z t a j w ∧ ¬Check b M t r a k v j w

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d : W → Z}
set_option maxHeartbeats 1200000 in
theorem synClashes (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => Clashes (a w) (b w) (c w)) := by
  unfold Clashes
  repeat' first | apply synPrior | quizStep

set_option maxHeartbeats 2000000 in
theorem synConflict (side : Bool) (i : Term v a) (j : Term v b) (k : Term v c) (u : Term v d) :
    Built v (fun w => Conflict side (a w) (b w) (c w) (d w)) := by
  unfold Conflict
  repeat' first | apply synClashes | apply synSwitch | apply synCheck | quizStep

namespace Zone
variable (u : Zone κ) {y z : Z} {T : SingularProduct.Moving.Table κ}
def AtPage (z : Z) (i : Page κ) := ∃ k y, z = u.address (.cell i k y)
def Inconsistent (y z : Z) :=
  ∃ i j : Page κ, (y = u.address (.skip i) ∧ u.AtPage z j ∧ i.first j) ∨
    (u.AtPage y i ∧ u.AtPage z j ∧ ¬i.first j ∧ ¬j.first i)
def Forbidden (T : SingularProduct.Moving.Table κ) (b : Bool) (x y z : Z) :=
  u.Inconsistent y z ∨ ∃ i : Page κ, x = u.address (.flag (i.key u.singular)) ∧
    ∃ k v j w, y = u.address (.cell i k v) ∧ z = u.address (.cell i j w) ∧
      ¬ SingularProduct.Moving.Fits (i.tree T b) k v j w

theorem clashes (l : Local κ M) (L : Singular.LocalGround κ)
    (n : y ∈ κ.ord.toZFSet) (r : z ∈ κ.ord.toZFSet) :
    Clashes M y z ↔ u.Inconsistent y z := by
  simp only [Clashes,u.onPage l,u.skip l n,u.anyCell l n,u.anyCell l r,u.prior l L,
    Inconsistent,AtPage]

theorem conflict (l : Local κ (site κ)) (L : Singular.LocalGround κ) (g : Chosen u.singular T)
    (b : Bool) (m : x ∈ κ.ord.toZFSet) (n : y ∈ κ.ord.toZFSet) (r : z ∈ κ.ord.toZFSet) :
    Conflict b (site κ) x y z ↔ u.Forbidden T b x y z := by
  simp only [Conflict,u.clashes l L n r,u.onPage l,u.switch l L m,sizeOfPage,
    below,u.cell l n,u.cell l r,u.check l g,Forbidden]
end Zone

open Rows (query queryEval)
def queries : Read.Queries :=
  ⟨query (P := fun m x _ _ => Good m x) (synGood (Syntax.first _) (Syntax.first _)),
   query (P := fun m x _ _ => Need m x) (synNeed (Syntax.first _) (Syntax.first _)),
   query (P := fun m x y _ => Answer m x y)
     (synAnswer (Syntax.first _) (Syntax.first _) (Syntax.first _)),
   fun b => query (P := Conflict b)
     (synConflict b (Syntax.first _) (Syntax.first _) (Syntax.first _) (Syntax.first _))⟩

structure Catalogue (u : Zone κ) (T : SingularProduct.Moving.Table κ)
    (Q : Read.Queries) : Prop where
  good : ∀ x ∈ κ.ord.toZFSet, Read.run Q.good (site κ) x x x ↔ ∃ f, x = u.address f
  need : ∀ x ∈ κ.ord.toZFSet, Read.run Q.need (site κ) x x x ↔ u.Asked x
  answer : ∀ x ∈ κ.ord.toZFSet, ∀ y ∈ κ.ord.toZFSet,
    Read.run Q.answer (site κ) x y y ↔ u.Response x y
  reject : ∀ b, ∀ x ∈ κ.ord.toZFSet, ∀ y ∈ κ.ord.toZFSet, ∀ z ∈ κ.ord.toZFSet,
    Read.run (Q.reject b) (site κ) x y z ↔ u.Forbidden T b x y z

theorem catalogue (u : Zone κ) (l : Local κ (site κ)) (L : Singular.LocalGround κ)
    {T : SingularProduct.Moving.Table κ} (g : Chosen u.singular T) :
    Catalogue u T queries :=
  ⟨fun _ h => (queryEval (P := fun m x _ _ => Good m x) _ _ _ _ _).trans (u.good l h),
   fun _ h => (queryEval (P := fun m x _ _ => Need m x) _ _ _ _ _).trans (u.need l h),
   fun _ h _ f => (queryEval (P := fun m x y _ => Answer m x y) _ _ _ _ _).trans
     (u.answer l h f),
   fun b _ h _ f _ t => (queryEval (P := Conflict b) _ _ _ _ _).trans
     (u.conflict l L g b h f t)⟩

end Singular.Wide
end
