module

public import Continuum.NameSupport

/-! # Moving a small support while fixing the original condition -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

open Set
variable {I J A : Type}

theorem cover (large : ℵ₀ ≤ #I) (e : I ↪ J) (s : Set I) (fin : s.Finite)
    (u : Set J) (bound : #u ≤ #I) :
    ∃ f : I ↪ J, (∀ i ∈ s, f i = e i) ∧ u ⊆ range f := by
  classical
  let v := range e ∪ u
  let g := e.codRestrict v (fun _ => Or.inl (mem_range_self _))
  have eq : #v = #I :=
    le_antisymm ((mk_union_le _ _).trans
      ((add_le_add mk_range_le bound).trans_eq (add_eq_self large)))
      (mk_le_of_injective g.injective)
  let _ : Infinite I := aleph0_le_mk_iff.mp large
  let _ : Infinite v := aleph0_le_mk_iff.mp (large.trans_eq eq.symm)
  have left := mk_compl_of_infinite s ((lt_aleph0_iff_set_finite.mpr fin).trans_le large)
  have right := mk_compl_of_infinite (g '' s)
    ((lt_aleph0_iff_set_finite.mpr (fin.image g)).trans_le (large.trans_eq eq.symm))
  obtain ⟨k⟩ := Cardinal.eq.mp (left.trans (right.trans eq).symm)
  obtain ⟨b,hb⟩ := (Equiv.Set.compl (Equiv.Set.image g s g.injective)).symm k
  refine ⟨b.toEmbedding.trans (Function.Embedding.subtype (fun j => j ∈ v)),?_,?_⟩
  · intro i hi
    exact congrArg Subtype.val (hb ⟨i,hi⟩)
  · intro x hx
    obtain ⟨i,hi⟩ := b.surjective ⟨x,Or.inr hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem send_eq {e f : I ↪ J} (p : Cohen I A) (h : ∀ i ∈ p.supp, f i = e i) :
    Cohen.push f p = Cohen.push e p := by
  suffices ∀ a b : I ↪ J, (∀ i ∈ p.supp, a i = b i) → Cohen.push a p ≤ Cohen.push b p from
    le_antisymm (this f e h) (this e f fun i hi => (h i hi).symm)
  intro a b eq j hj
  obtain ⟨i,rfl⟩ := Cohen.push_subset b p hj
  have hi : i ∈ p.supp := by
    change (Cohen.push b p).val (b i) ≠ none at hj
    rwa [Cohen.push_val] at hj
  rw [Cohen.push_val,← eq i hi,Cohen.push_val]

end Continuum.SmallName
