import SingularForcing
import Continuum.Packing
/-! The exact addresses use the full fourfold max-then-lexicographic order. -/
noncomputable section
namespace SingularProduct
open Continuum Cardinal Ordinal Set
open Singular (K)
def liftHt (n : ℕ) : Index (ht n) ↪ Bits :=
  Packing.lift (aleph_le_aleph.mpr (natCast_lt_omega0 _).le)
def tag := Packing.nat (show ℵ₀ ≤ K from aleph0_le_aleph _)
abbrev Quad := Bits × Bits × Bits × Bits
def raw : Fields → Quad
  | .inl x => (tag 0,x,tag 0,tag 0)
  | .inr ⟨n,i,k,y⟩ => (tag 1,i.val,liftHt n k,liftHt n y)

theorem rawInjective : Function.Injective raw := by
  have d := tag.injective.ne (show (0 : ℕ) ≠ 1 from by decide)
  rintro (x | ⟨n,⟨x,hx⟩,k,y⟩) (x' | ⟨m,⟨x',hx'⟩,k',y'⟩) eq
  · exact congrArg Sum.inl (congrArg (fun u : Quad => u.2.1) eq)
  · exact (d (congrArg Prod.fst eq)).elim
  · exact (d (congrArg Prod.fst eq.symm)).elim
  · have e : x = x' := congrArg (fun u : Quad => u.2.1) eq
    subst x' n m
    have a := (liftHt (rowOf x)).injective (congrArg (fun u : Quad => u.2.2.1) eq)
    have b := (liftHt (rowOf x)).injective (congrArg (fun u : Quad => u.2.2.2) eq)
    subst k' y'
    rfl

def four : Packing.Block K Quad :=
  let a := Packing.coord (show ℵ₀ ≤ K from aleph0_le_aleph _)
  a.pair (a.pair (a.pair a))
def address : Fields ↪ Bits :=
  (⟨raw,rawInjective⟩ : Fields ↪ Quad).trans four.rank

theorem canonicalRank (j : Fields) :
    Index.rank (address j) = typein four.earlier (raw j) :=
  four.rank_eq _

theorem entryAt (c : Bits → Bool) (b : Paths) (x : ZFSet.{0}) :
    x ∈ (code address c b).val ↔
      ∃ j, field c b j ∧ (typein four.earlier (raw j)).toZFSet = x := by
  constructor
  · intro h
    simp only [code,ZFSet.mem_sep] at h
    obtain ⟨_,j,d,e⟩ := h
    exact ⟨j,d,by rw [← canonicalRank]; exact e⟩
  · rintro ⟨j,h,rfl⟩
    rw [← canonicalRank]
    exact (exactField address c b j).mpr h
end SingularProduct
end
