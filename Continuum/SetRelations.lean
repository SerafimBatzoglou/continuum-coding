import Continuum.BooleanDomain
import Continuum.Prescription

/-! # Interpreting relations as genuine sets in the Boolean universe

All quantified subsets are allowed to be arbitrary Boolean sets.
Membership of the ordered tuples suffices to recover their relations.
-/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value

variable {P : Type} [Preorder P] [Nonempty P]

structure Coordinates (P I : Type) [Preorder P] [Nonempty P] where
  point : I → Obj P
  apart : ∀ {i j p}, (point i =ᴮ point j).atCond p → i = j

namespace Coordinates

variable {I J K : Type} (A : Coordinates P I) (B : Coordinates P J)

def ord (P : Type) [Preorder P] [Nonempty P] (o : Ordinal.{0}) : Coordinates P o.ToType :=
  ⟨fun i => ground P i.toOrd.val,fun {_ _ _} h =>
    Ordinal.ToType.mk.symm.injective (Subtype.ext (point_value h))⟩

def nat (P : Type) [Preorder P] [Nonempty P] : Coordinates P ℕ :=
  ⟨fun i => ground P i,fun {_ _ _} h => Nat.cast_injective (point_value h)⟩

def prod : Coordinates P (I × J) where
  point x := bSet.pair (A.point x.1) (B.point x.2)
  apart h := Prod.ext (A.apart (pair_eq h).1) (B.apart (pair_eq h).2)

def trace (x : Obj P) (i : I) : Value P := A.point i ∈ᴮ x

def write (f : I → Value P) : Obj P := bSet.mk I A.point f

theorem trace_write (f : I → Value P) : A.trace (A.write f) = f := by
  funext i
  apply Value.ext
  intro p
  rw [trace,write,bSet.mem,some_at]
  constructor
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,k,j,v,e⟩ := h q l
    exact ⟨r,k,(A.apart e).symm ▸ v⟩
  · exact fun h q l => ⟨q,le_rfl,i,Value.down _ l h,eq_refl _ _⟩

theorem contained (f : I → Value P) :
    A.write f ⊆ᴮ family A.point = ⊤ := by
  apply top_unique
  intro p _
  rw [write,bSet.subset,all_at]
  intro i
  rw [imp,imp_at]
  exact fun q _ _ => family_entry _ i q

/-- Full power set quantifier in the Boolean model. -/
def existsRel (F : (I → Value P) → Value P) : Value P :=
  ⨆ x : Obj P, (x ⊆ᴮ family A.point) ⊓ F (A.trace x)

theorem existsRel_eq (F : (I → Value P) → Value P) :
    A.existsRel F = ⨆ f, F f := by
  refine le_antisymm (iSup_le fun x => inf_le_right.trans (le_iSup _ _)) ?_
  apply iSup_le
  intro f
  refine le_iSup_of_le (A.write f) ?_
  rw [A.contained,A.trace_write,top_inf_eq]

def binary (F : (I → J → Value P) → Value P) :=
  (A.prod B).existsRel fun g => F (Function.curry g)

theorem binary_eq (F : (I → J → Value P) → Value P) :
    A.binary B F = ⨆ f, F f := by
  rw [binary,existsRel_eq]
  exact le_antisymm (iSup_le fun _ => le_iSup _ _)
    (iSup_le fun f => le_iSup_of_le (Function.uncurry f) le_rfl)

def ternary (C : Coordinates P K) (F : (I → J → K → Value P) → Value P) :=
  A.binary (B.prod C) fun g => F (fun i => Function.curry (g i))

theorem ternary_eq (C : Coordinates P K) (F : (I → J → K → Value P) → Value P) :
    A.ternary B C F = ⨆ f, F f := by
  rw [ternary,binary_eq]
  exact le_antisymm (iSup_le fun _ => le_iSup _ _)
    (iSup_le fun f => le_iSup_of_le (fun i => Function.uncurry (f i)) le_rfl)

end Coordinates
end Continuum.SmallName
end
