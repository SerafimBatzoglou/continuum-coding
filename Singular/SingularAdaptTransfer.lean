import SingularAdaptReady
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt.Apply
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Check (big cells)
open Sentence (Input Quiz Out args call core task compile sigma Prepared read call_comp checked
  read_value unique hit full value subset_shift)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {A : Built top book P}

variable {b x y w : Obj P} {i : Token}
open StationaryName (Name)

variable {κ : Cardinal.{0}}

theorem treesAt (inf : ℵ₀ ≤ κ) (cap : CollectsAt κ P) {I : Type} [Fintype I] (y : I → Candidates κ P) (p : P) :
    ∃ r ≤ p, ∃ t : I → Tree κ P, ∀ i,
      ((y i).val =ᴮ (t i).name.interpretation).atCond r := by
  classical
  suffices h : ∀ s : Finset I, ∃ r ≤ p, ∃ t : I → Tree κ P, ∀ i ∈ s,
      ((y i).val =ᴮ (t i).name.interpretation).atCond r by
    obtain ⟨r,l,t,u⟩ := h Finset.univ
    exact ⟨r,l,t,fun i => u i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,fun _ => .node ∅ (fun j => j.property.elim)
      (fun j => j.property.elim),by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,l,t,u⟩ := ih
    have m := (y a).property.in_domain_at inf cap le_rfl r
    obtain ⟨v,k,b,e⟩ := (family_mem ..).mp m r le_rfl
    refine ⟨v,k.trans l,Function.update t a b,?_⟩
    intro i hi
    by_cases eq : i = a
    · rw [eq,Function.update_self]
      exact e
    · rw [Function.update_of_ne eq]
      exact Value.down _ k (u i ((Finset.mem_insert.mp hi).resolve_left eq))


theorem relativeAt {U E : Type} [Fintype U] [Fintype E] {φ : PiTwo U E}
    (inf : ℵ₀ ≤ κ) (cap : CollectsAt κ P) (h : Transfer.Answered P κ φ) :
    truth φ.relative (fun _ => SmallName.domain κ P) = ⊤ := by
  rw [SmallName.domain,relative_truth]
  apply top_unique
  intro p _
  apply (all_at ..).mpr
  intro a
  apply (some_at ..).mpr
  intro q _
  let x : U → Candidates κ P := fun i => ⟨_,subtree inf (a i).name⟩
  obtain ⟨r,k,y,g⟩ := h x q
  obtain ⟨v,b,t,e⟩ := treesAt inf cap y r
  refine ⟨v,b.trans k,t,truth_subst _ (Value.down _ b g) ?_⟩
  rintro (i|i)
  · exact eq_refl _ _
  · exact e i

end Singular.Signal.Adapt.Apply
end
