module

public import Continuum.Relativize

/-! # An actual set H and a single bounded satisfaction assertion about it -/

@[expose] public section
namespace Continuum.FiniteHeight.Unified
open Language Cardinal

/-- One set containing precisely the objects in H(ω_{m+1}).
The surjection used for this construction has no sentence hypothesis. -/
noncomputable def universeSet (m : ℕ) : ZFSet.{0} :=
  ZFSet.range fun s : Set (Points m) => (Pointed.value s).val

theorem universeSet_mem (m : ℕ) (x : ZFSet.{0}) :
    x ∈ universeSet m ↔ Height.At (base (m+1)) x := by
  rw [universeSet,ZFSet.mem_range,← height]
  constructor
  · rintro ⟨s,rfl⟩
    exact (Pointed.value s).property
  · intro h
    obtain ⟨s,e⟩ := Pointed.value_onto (⟨x,h⟩ : V m)
    exact ⟨s,congrArg Subtype.val e⟩

theorem universeSet_transitive (m : ℕ) : (universeSet m).IsTransitive := by
  intro x hx y hy
  exact (universeSet_mem _ _).mpr (Height.down ((universeSet_mem _ _).mp hx) hy)

theorem satisfaction (n : ℕ) (h : 3 ≤ n) :
    (sigma n h).relative.eval belongs (fun _ => universeSet (n-1)) ↔
      (sigma n h).holds (Rel (Height.At (base n))) := by
  refine PiTwo.relative_iff _ (closedAt _) _ ?_
  intro x
  rw [universeSet_mem,show n-1+1 = n by omega]

theorem set_plateau (n : ℕ) (h : 3 ≤ n)
    (s : (sigma n h).relative.eval belongs (fun _ => universeSet (n-1)))
    (i : ℕ) (hi : i < n) :
    (r i).powerset.card = (r n).card := by
  have g := plateau n h ((satisfaction n h).mp s) i hi
  rw [ZFSet.card_powerset,r,r,Ordinal.card_toZFSet,Ordinal.card_toZFSet,
    card_ord,card_ord]
  exact g

end Continuum.FiniteHeight.Unified
