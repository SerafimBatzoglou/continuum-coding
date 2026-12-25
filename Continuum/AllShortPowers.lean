import Continuum.ShortUniverse
import Continuum.HereditaryDomain

/-! # One simultaneous bound for every shorter length -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}


variable [Nonempty P]

theorem height_infinite (i : ℕ) : ℵ₀ ≤ height i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact (height_reg i).unct.le

theorem StageData.sequence_list (s : StageData P n) (l : i ≤ n) :
    ∃ F : Index (height i) × Index (height i) → Obj P,
      sequences P (height i) =ᴮ family F = ⊤ := by
  choose F eq using s.each_length l
  have same (a : Index (height i)) (p : P) :
      (byLength P a =ᴮ family (F a)).atCond p := by
    rw [eq]
    trivial
  refine ⟨Function.uncurry F,?_⟩
  rw [eq_iff_subset_subset,subset_unfold',subset_unfold']
  apply top_unique
  intro p _
  rw [inf_at,all_at,all_at]
  constructor
  · intro x
    apply (imp_at ..).mpr
    intro q _ m
    apply (family_mem ..).mpr
    intro r d
    obtain ⟨t,k,a,h⟩ := (some_at ..).mp (sequences_at.mp m) r d
    obtain ⟨u,v,b,e⟩ := (family_mem ..).mp
      (mem_subst (eq_refl _ _) (same a t) h) t le_rfl
    exact ⟨u,v.trans k,(a,b),e⟩
  · intro x
    apply (imp_at ..).mpr
    intro q _ m
    apply sequences_at.mpr
    apply (some_at ..).mpr
    intro r d
    obtain ⟨t,k,⟨a,b⟩,e⟩ := (family_mem ..).mp m r d
    exact ⟨t,k,a,mem_subst (eq_flip e) (eq_flip (same a t)) (family_entry (F a) b t)⟩

theorem StageData.sequences_upper (s : StageData P n) (l : i ≤ n) :
    SmallName.Internal.compare (sequences P (height i)) (ground P (height i).ord) = ⊤ := by
  obtain ⟨F,eq⟩ := s.sequence_list l
  apply top_unique
  intro p _
  obtain ⟨f,hf⟩ := family_cover F
    (Iteration.ListName.prod (height_infinite i) (mk_ord_toType _).le (mk_ord_toType _).le) p
  have h := (cover_iff ..).mpr hf
  have e : (sequences P (height i) =ᴮ family F).atCond p := by rw [eq]; trivial
  exact pick_at f (FiniteHeight.Template.Boolean.inj_subst (eq_flip e) (eq_refl _ _) h)

theorem sequences_lower (inf : ℵ₀ ≤ μ) :
    SmallName.Internal.compare (ground P μ.ord) (sequences P μ) = ⊤ := by
  have lt : 1 < μ.ord := by
    apply lt_ord.mpr
    simpa using (one_lt_aleph0.trans_le inf)
  have sub (p : P) : (bSet.functions (ground P 1) (ground P μ.ord) ⊆ᴮ sequences P μ).atCond p := by
    rw [subset_unfold',all_at]
    intro x
    apply (imp_at ..).mpr
    intro q _ m
    rw [sequences_eq]
    exact pick_at (ground P 1) ⟨mem_lt lt q,m⟩
  apply top_unique
  intro p _
  have h : (SmallName.Internal.compare (ground P μ.ord)
      (bSet.functions (ground P 1) (ground P μ.ord))).atCond p := by
    rw [constant_bound 1 one_ne_zero]
    trivial
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,k,f,t⟩ := (some_at ..).mp h q l
  obtain ⟨g,v⟩ := FiniteHeight.Template.Boolean.inj_larger t (sub r)
  exact ⟨r,k,g,v⟩

theorem StageData.short_exponent (s : StageData P n) (l : i ≤ n) :
    let a := ground P (height i).ord
    let f := sequences P (height i)
    SmallName.Internal.compare f a ⊓ SmallName.Internal.compare a f = ⊤ :=
  inf_eq_top_iff.mpr ⟨s.sequences_upper l,sequences_lower (height_infinite i)⟩

end Continuum.Preparation.Batch
end
