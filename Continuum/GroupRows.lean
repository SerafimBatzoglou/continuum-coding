import Continuum.ColorSelection

/-! # Writing the missing-tag pattern on the selected countable family -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {P R V I J X Y : Type} [Preorder P] [Preorder R]
    {s : I → Set V} {idx : I → Kappa} {a : I → P} {root : Set V} {p : P}

open Function

open Iteration.Prescribe (Raw)
variable {K : Type}

open Iteration.Prescribe SmallName BooleanTest Test
open Iteration.Prescribe.Whole

namespace Colors
variable {r : Set (Sites V X Y)} {u : I → Raw V X Y}

variable {S : Type} {y : I → Set S} {o : Set S}

open Tags Presentation
variable {L : Type} [Countable L] {j : Mu}

abbrev Slots (j : Mu) := Slot j × ℕ

def Padded (b : ArrayOrder) (v : L → Addresses) (ν : Mu) :=
  (∀ x ∈ b.dom, x.2 < ν) ∧ ∀ l δ, δ < ν → (v l,δ) ∈ b.dom

theorem pad (b : ArrayOrder) (v : L → Addresses) :
    ∃ ν, ∃ c ≤ b, Padded c v ν := by
  obtain ⟨ν,h⟩ := b.bounded
  exact ⟨ν,A.pad b v ν h⟩

theorem groups {b : Slots j → ArrayOrder} {v : Slots j → L → Addresses}
    (inj : ∀ i, Injective (v i)) (sep : ∀ i k, i ≠ k → ∀ l m, v i l ≠ v k m)
    (pair : ∀ i k, Compatible (b i) (b k)) {ν : Mu} (pad : ∀ i, Padded (b i) (v i) ν)
    (same : ∀ i k l δ, δ < ν → (b i).val (v i l,δ) = (b k).val (v k l,δ))
    {tag : L → Mu} (miss : ∀ l, j ≠ tag l) :
    ∃ r : ArrayOrder, (∀ i, r ≤ b i) ∧ ∀ z, r.Matches (uncurry z) →
      ∀ a a₁ e, Presentation.K (rep j) a a₁ e → ∀ n m k l,
        Free (G (tag l)) z (v (a,n) l) (v (a₁,m) l) (v (e,k) l) := by
  obtain ⟨s,low,dom⟩ := A.amalgamate b pair
  let f (x : Slots j × L) := (v x.1 x.2,ν)
  have finj : Injective f := by
    rintro ⟨i,l⟩ ⟨k,m⟩ e
    have g : v i l = v k m := congrArg Prod.fst e
    by_cases h : i = k
    · subst k
      rw [inj _ g]
    · exact (sep _ _ h _ _ g).elim
  have new (x) : f x ∉ s.dom := by
    rw [dom]
    intro h
    obtain ⟨i,m⟩ := mem_iUnion.mp h
    exact (lt_irrefl ν) ((pad i).1 _ m)
  let w := extend f (fun x => Tags.label j x.1.1) s.val
  let r := A.make _ (s.small.union (countable_range f)) w
  have le : r ≤ s := by
    apply A.make_le subset_union_left
    intro x hx
    apply extend_apply'
    rintro ⟨a,rfl⟩
    exact new a hx
  refine ⟨r,fun i => le.trans (low i),?_⟩
  intro z hz a a₁ e edge n m k l
  have eq (i o : Slots j) (δ) (lt : δ < ν) : z (v i l) δ = z (v o l) δ :=
    ((hz.weaken (le.trans (low i))) _ ((pad i).2 l δ lt)).trans
      ((same i o l δ lt).trans ((hz.weaken (le.trans (low o))) _ ((pad o).2 l δ lt)).symm)
  have read (i : Slots j) : z (v i l) ν = Tags.label j i.1 := by
    have seen : f (i,l) ∈ r.dom := Or.inr (mem_range_self _)
    have hm : r.Matches w := A.matches_make
    exact (hz _ seen).trans ((hm _ seen).symm.trans
      (finj.extend_apply (fun x => Tags.label j x.1.1) s.val (i,l)))
  exact ⟨ν,fun δ lt => ⟨eq _ _ δ lt,eq _ _ δ lt⟩,j,miss l,a,a₁,e,
    read (a,n),read (a₁,m),read (e,k),edge⟩

end Colors
end Continuum.Preparation
end
