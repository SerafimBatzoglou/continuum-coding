import Continuum.VisitExtension

/-! # Density of arbitrary bounded enlargements in the named table order -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


namespace Sheet
variable {a c : Sheet E D}


theorem new_row (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b)) (sz : #S < κ) (p : P) (i : Index κ) :
    ∃ q ≤ p, ∃ h > i, SeparatedAt E S h q ∧
      ∃ t, ∀ r ≤ q, ∀ j x, (assignment E D S h j x).atCond r → j < t := by
  obtain ⟨C,club,g⟩ := separates reg cp bij sz
  have := reg.no_max
  obtain ⟨k,lt⟩ := exists_gt i
  obtain ⟨r,l,h,m⟩ := (some_at ..).mp ((club p).1 k) p le_rfl
  obtain ⟨q,d,t,v⟩ := assignment_bound (D := D) reg cp bij sz h.val r
  exact ⟨q,d.trans l,h.val,lt.trans_le h.property,SeparatedAt_down (g _ _ m) d,t,v⟩

theorem jump (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b)) (a : Sheet E D)
    (sub : a.support ⊆ S) (sz : #S < κ) (i : Index κ) :
    ∃ c ≤ a, c.support = S ∧ i < c.height := by
  obtain ⟨q,d,h,k,sep,t,v⟩ := new_row (D := D) reg cp bij sz a.first (max a.height i)
  have z := a.extend_keeps sub ((le_max_left _ _).trans_lt k) d
  exact ⟨_,Prefix.finish_le _ _ z bij sz le_rfl sep t v,rfl,(le_max_right _ _).trans_lt k⟩

theorem activate (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b)) (a : Sheet E D) (b : Address κ μ) (i : Index κ) :
    ∃ c ≤ a, b ∈ c.support ∧ i < c.height := by
  have small : #↥(({b} : Set (Address κ μ)) ∪ a.support) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt reg.unct.le (mk_lt_aleph0.trans reg.unct) a.small)
  obtain ⟨c,l,e,d⟩ := jump reg cp bij a subset_union_right small i
  exact ⟨c,l,e.symm ▸ Set.mem_union_left _ (Set.mem_singleton b),d⟩

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
