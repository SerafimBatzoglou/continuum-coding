import SingularSignalSchedule
import Continuum.DenseQuotient
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

namespace Stage
open Preparation Sealing BooleanTest
open FiniteHeight (base Points)
open FiniteHeight.Tower.Syntax (first_eq)
open Iteration.Prescribe (compose)
open Iteration.Blocks (Coord block digit slot)

variable {κ τ : Cardinal.{0}} {J : Type}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

open Iteration (Plan Trees)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Blocks (Entries Writes full)
open Iteration.ListName (prod cohen)
open Preparation.Bottom (Base start trees)
variable {G : Arithmetic (base 0) (base 1)}
variable {V X : Type}
    {U : J → Stem (base 1) → Value P}
    {T : TreesAt G U}
    {pin : Coord κ τ × Bool ↪ J} {A : LabelsAt P V}

open Preparation.Batch.Dense
open Iteration.Prescribe (alongMap)
open FiniteHeight.Tower.Eval (Bits)
variable {D : Set R} (d : ∀ x, ∃ y ∈ D, y ≤ x) {m : ℕ} {B : Bits m R}

abbrev image (d : ∀ x, ∃ y ∈ D, y ≤ x) (B : Bits m R) : Bits m D :=
  fun k u v => pull (along d) (B k u v)

def lowerPath {r : R} {p : D} (l : p.val ≤ r) (h : FiniteHeight.Tower.Eval.Through B r) :
    FiniteHeight.Tower.Eval.Through (image d B) p where
  D j x q := q ≤ p ∧ ∃ t, q.val ≤ t ∧ h.D j x t
  below a := a.1
  dense j q k := by
    obtain ⟨t,e,x,b⟩ := h.dense j q (le_trans k l)
    obtain ⟨v,u,w⟩ := d t
    exact ⟨⟨v,u⟩,w.trans e,x,le_trans (w.trans e) k,t,w,b⟩
  level := by
    rintro i x q ⟨_,t,k,m⟩
    exact Value.down (B 2 x i) k (h.level m)
  unique := by
    rintro _ _ _ _ _ ⟨_,a,u,i⟩ ⟨_,b,v,j⟩ ⟨z,k,m⟩
    exact h.unique i j ⟨z.val,le_trans k u,le_trans m v⟩
  coherent := by
    rintro _ _ _ _ _ _ l ⟨_,a,u,i⟩ ⟨_,b,v,j⟩ z k m
    exact h.coherent l i j z.val (le_trans k u) (le_trans m v)

def upperPath {p : D} (h : FiniteHeight.Tower.Eval.Through (image d B) p) :
    FiniteHeight.Tower.Eval.Through B p.val where
  D j x r := ∃ q : D, q.val = r ∧ h.D j x q
  below := by rintro _ _ _ ⟨_,rfl,u⟩; exact h.below u
  dense j r k := by
    obtain ⟨u,w,m⟩ := d r
    obtain ⟨q,l,x,b⟩ := h.dense j ⟨u,w⟩ (m.trans k)
    exact ⟨q.val,le_trans l m,x,q,rfl,b⟩
  level := by rintro _ _ _ ⟨_,rfl,u⟩; exact h.level u
  unique := by
    rintro _ _ _ _ _ ⟨a,rfl,i⟩ ⟨b,rfl,j⟩ ⟨z,k,m⟩
    obtain ⟨u,w,t⟩ := d z
    exact h.unique i j ⟨⟨u,w⟩,t.trans k,t.trans m⟩
  coherent := by
    rintro i a x y _ _ l ⟨q,rfl,u⟩ ⟨r,rfl,v⟩ z k m
    apply Value.regular
    intro t e
    obtain ⟨b,w,c⟩ := d t
    exact ⟨b,c,h.coherent l u v ⟨b,w⟩ (c.trans (e.trans k)) (c.trans (e.trans m))⟩

theorem pathDown (B : Bits m R) :
    pathValue (image d B) = pull (along d) (pathValue B) := by
  apply Value.ext
  intro p
  constructor
  · intro f t l
    obtain ⟨q,b,k⟩ := d t
    obtain ⟨r,w,⟨g⟩⟩ := f ⟨q,b⟩ (k.trans l)
    exact ⟨r.val,le_trans w k,⟨upperPath d g⟩⟩
  intro f q l
  obtain ⟨t,g,⟨h⟩⟩ := f q.val l
  obtain ⟨z,b,e⟩ := d t
  exact ⟨⟨z,b⟩,e.trans g,⟨lowerPath d e h⟩⟩

theorem surjective : Function.Surjective (pull (along d)) := by
  intro b
  exact ⟨(returnMap d).read b,Value.ext fun p => (returnMap d).test (s := p) rfl _⟩

end Stage
end Singular.Signal
end
