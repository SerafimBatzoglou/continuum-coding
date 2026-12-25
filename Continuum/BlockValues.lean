import Continuum.JointReply
import Continuum.ClosedTransfer

/-! # The closed sentence over the internally defined hereditary domain -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α : Type} {p q : P} {m : ℕ}
open Iteration.Final Tower.Eval BooleanTest.Game
variable {n : ℕ} {F : Language.Matrix (Params (n+1))}
    {i x y d e w u c : Entry (n+1) P}

theorem trees (cap : Collects (base m) P) {I : Type} [Fintype I] (y : I → Entry m P) (p : P) :
    ∃ r ≤ p, ∃ t : I → Tree (base m) P, ∀ i,
      ((y i).val =ᴮ (t i).name.interpretation).atCond r := by
  classical
  suffices h : ∀ s : Finset I, ∃ r ≤ p, ∃ t : I → Tree (base m) P, ∀ i ∈ s,
      ((y i).val =ᴮ (t i).name.interpretation).atCond r by
    obtain ⟨r,l,t,u⟩ := h Finset.univ
    exact ⟨r,l,t,fun i => u i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,fun _ => .node ∅ (fun j => j.property.elim)
      (fun j => j.property.elim),by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,l,t,u⟩ := ih
    have m := (y a).property.in_domain (aleph0_le_aleph _) cap le_rfl r
    obtain ⟨v,k,b,e⟩ := (family_mem ..).mp m r le_rfl
    refine ⟨v,k.trans l,Function.update t a b,?_⟩
    intro i hi
    by_cases eq : i = a
    · rw [eq,Function.update_self]
      exact e
    · rw [Function.update_of_ne eq]
      exact Value.down _ k (u i ((Finset.mem_insert.mp hi).resolve_left eq))

theorem at_height (lev : FiniteLevels P) (cap : Collects (base (n+1)) P) (rep : Realizes P F) (s : Preparation.NamedClauses n P) :
    truth (sentence F).relative (fun _ => domain (base (n+1)) P) = ⊤ := by
  rw [domain,relative_truth]
  apply top_unique
  intro p _
  apply (all_at ..).mpr
  intro a
  apply (some_at ..).mpr
  intro q l
  let x : U (n+1) → Entry (n+1) P :=
    fun i => ⟨_,subtree (aleph0_le_aleph _) (a i).name⟩
  obtain ⟨r,k,y,h⟩ := answer lev cap rep s x p q l
  obtain ⟨v,b,t,e⟩ := trees cap y r
  refine ⟨v,b.trans k,t,truth_subst _ (Value.down _ b h) ?_⟩
  rintro (i|i)
  · exact eq_refl _ _
  · exact e i

theorem closed_named (lev : FiniteLevels P) (cap : Collects (base (n+1)) P)
    (rep : Realizes P F) (s : Preparation.NamedClauses n P) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (overH (n+1) (sentence F)) = ⊤ := by
  rw [overH_levels lev cap]
  exact at_height lev cap rep s

theorem closed_of_levels (lev : FiniteLevels P) (cap : Collects (base (n+1)) P)
    (rep : Realizes P F) (s : Clauses n P) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (overH (n+1) (sentence F)) = ⊤ := by
  exact closed_named lev cap rep (Preparation.of_clauses s)

theorem closed (ccc : CCC P) (rep : Realizes P F) (s : Clauses n P) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (overH (n+1) (sentence F)) = ⊤ := by
  exact closed_of_levels (finite_ccc ccc) (ccc.collects (aleph0_le_aleph _)) rep s

end Continuum.FiniteHeight.Template.Boolean
end
