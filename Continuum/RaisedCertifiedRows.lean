import Continuum.RaisedPowerRows
import Continuum.Comparison

/-! # A certified graph for the new subsets on every cone -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Preparation.Batch (width infinite height_le)
open Template Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : NodeAt (m+1) → Obj P → Value P}
    {x y z : Obj P} {i j : NodeAt (m+1)}

open Language.Matrix (add)
open Iteration.Final
variable {F : Language.Matrix (Params m)}

variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}


def checksRow (m : ℕ) (φ : Existential FiniteHeight.Entry) (b x bag : Obj P) :=
  truth φ.check (add (entry (topSet P m) b x) bag)

/-- Soundness allows an arbitrary certificate from V. Completeness
gives small names for both the enumerated object and its certificate. -/
structure Certified (p : P) (G : NodeAt (m+1) → Obj P → Value P)
    (φ : Existential FiniteHeight.Entry) : Prop where
  sound : ∀ i x bag q, q ≤ p → (checksRow m φ (atOrd P m i).val x bag).atCond q →
    (G i x).atCond q
  give : ∀ i x q, q ≤ p → (G i x).atCond q → dense q fun r =>
    ∃ y w : Entry m P, (x =ᴮ y.val).atCond r ∧
      (checksRow m φ (atOrd P m i).val y.val w.val).atCond r

theorem check_congr {c : Obj P} (e : (b =ᴮ c).atCond p) (a : (x =ᴮ y).atCond p)
    (h : (checksRow m φ b x bag).atCond p) : (checksRow m φ c y bag).atCond p := by
  apply truth_subst _ h
  rintro (_|(_|_|_))
  all_goals first | exact e | exact a | exact eq_refl _ _

def projBody (F : Language.Matrix (Params m)) : Language.Matrix Lookup.PairSlots :=
  (Lookup.formula F).check.rename (add (Lookup.params (.inl (some .k)) (.inl (some .b))
    (.inl (some .x)) (.inr 0)) (.inr 1))

theorem proj_body (b x bag : Obj P) (t : Fin 2 → Obj P) :
    let v := Sum.elim (add (entry (topSet P m) b x) bag) t
    truth (projBody F) v =
      truth (Lookup.formula F).check (add (Lookup.params (topSet P m) b x (t 0)) (t 1)) := by
  intro v
  have e : v ∘ add (Lookup.params (.inl (some .k)) (.inl (some .b)) (.inl (some .x))
      (.inr 0)) (.inr 1) = add (Lookup.params (topSet P m) b x (t 0)) (t 1) := by
    funext i
    rcases i with _|(_|_|_|_) <;> rfl
  rw [projBody,truth_rename,e]

variable {n : ℕ} {F : Language.Matrix (Params (n+1))}

theorem power_certified (basis : Batch.Basis P n 0) :
    Certified p (powerRow F) (Lookup.project F) := by
  constructor
  · intro i x w q _ h
    apply row_at.mpr
    intro r l
    obtain ⟨s,d,t,g⟩ := read_vec _ (projBody F) h r l
    rw [proj_body (F := F) (atOrd P (n+1) i).val x w t] at g
    obtain ⟨v,u,j,e,b,a,_,g'⟩ := lookup_sound basis g s le_rfl
    exact ⟨v,u.trans d,e,b,replace_row (eq_flip a) (eq_refl _ _) g'⟩
  · intro i x q _ h r l
    obtain ⟨s,k,d,w,b⟩ := row_at.mp h r l
    let y := write ((points P (n+1)).trace x)
    have e := local_set b.2.1
    obtain ⟨z,t⟩ := lookup_complete basis (atOrd P (n+1) i) y d w (replace_row (eq_refl _ _) e b)
    let T : Fin 2 → Entry (n+1) P := ![d,z]
    have small : Packed (width (n+1)) (family (objects T)) := Packed.of_family (infinite (n+1)) _
      (mk_lt_aleph0.le.trans (infinite (n+1))) (fun j => (T j).property)
    refine ⟨s,k,y,⟨_,small⟩,e,?_⟩
    refine give_vec (f := projBody F) (objects T) id rfl ?_
    rw [proj_body (F := F) (atOrd P (n+1) i).val y.val _ (objects T ∘ id)]
    exact t

end Continuum.FiniteHeight.Raised
end
