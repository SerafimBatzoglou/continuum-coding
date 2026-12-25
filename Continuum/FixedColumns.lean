import Continuum.TablePersistence
import Continuum.TableNames

/-! # The actual column of a ground enumeration as a Boolean order type -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Table
open Cardinal Set Value SmallName SmallName.Internal bSet
open Preparation.Batch (BijAt HasType induced_at)
open BooleanTest.Game (pick_at)

variable {ρ : Cardinal.{0}} {P : Type} [Preorder P] {b : Address ρ}

def namedEnum (P : Type) [Preorder P] (e : Enum b) :=
  fun i j => Value.const P (e i = j)

theorem named_bij (e : Enum b) (p : P) : BijAt p (namedEnum P e) := by
  refine ⟨fun i => pick_at (e i) rfl,fun j => pick_at (e.symm j) (e.apply_symm_apply _),?_⟩
  intro q l i k j m u v
  change e i = j at u
  change e k = m at v
  subst j m
  exact e.injective.eq_iff.symm

def enumerated (e : Enum b) (u : Index ρ) : Iio u ≃ initial e u :=
  Equiv.ofBijective (fun i : Iio u => (⟨(e i.val).val,i.val,i.property,rfl⟩ : initial e u)) (by
    constructor
    · intro i j h
      exact Subtype.ext (e.injective (Subtype.ext (congrArg (fun x : initial e u => x.val) h)))
    · rintro ⟨x,i,l,rfl⟩
      exact ⟨⟨i,l⟩,rfl⟩)

variable [Nonempty P]

theorem column_type (e : Enum b) (u : Index ρ) (p : P) :
    HasType (namedEnum P e) u (Index.rank (column e u)) p := by
  rw [column_rank]
  let r := LT.lt (α := initial e u)
  let f := enumerated e u
  let g := fun i => ground P (Ordinal.typein r (f i))
  have eq : (family g =ᴮ ground P (Ordinal.type r)).atCond p := by
    rw [Internal.eq_iff]
    intro x q _
    rw [family_mem,mem_ground]
    constructor
    · intro h s l
      obtain ⟨t,d,i,a⟩ := h s l
      exact ⟨t,d,_,Ordinal.typein_lt_type r (f i),a⟩
    · intro h s l
      obtain ⟨t,d,a,m,hx⟩ := h s l
      obtain ⟨z,rfl⟩ := Ordinal.typein_surj r m
      obtain ⟨i,rfl⟩ := f.surjective z
      exact ⟨t,d,i,hx⟩
  refine ⟨g,⟨?_,FiniteHeight.Values.transfer_transitive (ground_transitive _ _) (eq_flip eq),?_⟩,eq⟩
  · intro i j q l h
    exact f.injective (Ordinal.typein_injective r (point_value h))
  · intro i j q _
    have a : (namedEnum P e i.val (e i.val)).atCond q := rfl
    have c : (namedEnum P e j.val (e j.val)).atCond q := rfl
    refine (induced_at (u := u) (i := i) (j := j) (named_bij e) a c).trans ?_
    change r (f i) (f j) ↔ (g i ∈ᴮ g j).atCond q
    exact ⟨fun l => mem_lt ((Ordinal.typein_lt_typein r).mpr l) q,
      fun m => (Ordinal.typein_lt_typein r).mp (lt_of_mem m)⟩

end Continuum.Table
end
