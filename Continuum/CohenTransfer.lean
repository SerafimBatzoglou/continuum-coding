module

public import Continuum.CohenMove

/-! # Transfer of the Π₂ forcing recursion to a larger terminal Cohen product -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

variable {I J A U E : Type} [Fintype U] [Fintype E] {φ : PiTwo U E}

theorem transfer (inf : ℵ₀ ≤ κ) (large : κ ≤ #I) (e : I ↪ J)
    {p : Cohen I A} (yes : forces κ p φ) :
    forces κ (Cohen.push e p) φ := by
  intro x q qp
  obtain ⟨f,fixes,sub⟩ := cover (inf.trans large) e p.supp p.fin _
    ((tuple_bound inf x).trans large)
  let a := map (Cohen.pull f) ∘ x
  have eq : map (Cohen.push f) ∘ a = x := by
    funext i
    exact recover f _ ((Set.iUnion_subset_iff.mp sub) i)
  rw [← send_eq p fixes] at qp
  have le := Cohen.pull_mono f qp
  rw [Cohen.pull_push] at le
  obtain ⟨r,rq,y,ok⟩ := yes a _ le
  obtain ⟨s,sq,es⟩ := Cohen.exact_lift f q r rq
  refine ⟨s,sq,map (Cohen.push f) ∘ y,?_⟩
  have env : Sum.elim x (map (Cohen.push f) ∘ y) =
      map (Cohen.push f) ∘ Sum.elim a y := by
    funext z
    cases z with
    | inl i => exact congrFun eq.symm i
    | inr j => rfl
  rw [env]
  exact ((cohen f).check_iff _ _ s).mpr (show check _ _ (Cohen.pull f s) from es.symm ▸ ok)

/-- Reindex even the individual bits if necessary. Only the final
embedding preserves the distinction between positions and columns. -/
theorem add_reals (inf : ℵ₀ ≤ κ) (large : κ ≤ #I) (e : I ↪ J)
    {p : Cohen.AddReals I} (yes : forces κ p φ) :
    forces κ (Cohen.push (e.prodMap (Function.Embedding.refl ℕ)) p) φ :=
  transfer inf (large.trans (mk_le_of_injective
    (show Function.Injective (fun i : I => (i,(0 : ℕ))) from
      fun _ _ h => congrArg Prod.fst h))) _ yes

end Continuum.SmallName
