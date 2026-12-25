import Continuum.FunctionPower

/-! # Short function lists at the first infinite height -/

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


theorem FunctionAt.finite [Finite I] {F : I → J → Value P} (h : FunctionAt F p) :
    ∃ q ≤ p, ∃ f : I → J, ∀ i, (F i (f i)).atCond q := by
  suffices ∀ s : Set I, s.Finite → ∃ q ≤ p, ∀ i ∈ s, ∃ j, (F i j).atCond q by
    obtain ⟨q,l,a⟩ := this Set.univ Set.finite_univ
    choose f e using fun i => a i (Set.mem_univ i)
    exact ⟨q,l,f,e⟩
  intro s fin
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨p,le_rfl,by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨q,l,g⟩ := ih
    obtain ⟨r,k,j,e⟩ := (some_at ..).mp (h.total i) q l
    refine ⟨r,k.trans l,?_⟩
    rintro a (rfl|m)
    · exact ⟨j,e⟩
    obtain ⟨b,d⟩ := g a m
    exact ⟨b,Value.down _ k d⟩

theorem finite_lists (lt : #I < ℵ₀) (inf : ℵ₀ ≤ μ) : ListsMaps P I (Index μ) μ := by
  obtain ⟨_⟩ := lt_aleph0_iff_fintype.mp lt
  have sz : #(I → Index μ) ≤ #(Index μ) := by
    rw [mk_arrow,mk_fintype I,lift_id,lift_id,show #(Index μ) = μ from mk_ord_toType _]
    exact power_nat_le (n := Fintype.card I) inf
  obtain ⟨e⟩ := (le_def _ _).mp sz
  obtain ⟨a⟩ := Index.nonempty inf
  let f := Function.extend e id (fun _ _ => a)
  refine ⟨fun j i k => Value.const P (k = f j i),fun j p =>
    ⟨fun i => pick_at (f j i) rfl,fun _ _ _ _ _ x y => Eq.trans x (Eq.symm y)⟩,?_⟩
  intro F p h
  obtain ⟨q,l,g,m⟩ := h.finite
  refine ⟨q,l,e g,fun i j r d => ?_⟩
  have eq : f (e g) = g := e.injective.extend_apply _ _ _
  change (j = f (e g) i) ↔ _
  rw [eq]
  exact ⟨fun k => (show j = g i from k).symm ▸ Value.down _ d (m i),
    fun k => h.single r (d.trans l) i j (g i) k (Value.down _ d (m i))⟩



/-- All names for functions of length less than the current i-th
aleph occur locally in one list of that length bound. -/
theorem StageData.short_maps (s : StageData P n) (l : i ≤ n) (lt : #I < height i) :
    ListsMaps P I (Index (height i)) (height i) := by
  cases i with
  | zero => exact finite_lists lt le_rfl
  | succ i =>
    have lt' : #(Index (height i)) < height (i+1) :=
      (mk_ord_toType _).trans_lt ((height_le i).trans_lt (Order.lt_succ _))
    have h (k : Index (height (i+1))) : Nonempty (Hits P (height i) (Set.Iio k)) :=
      s.collapsed i (Nat.le_of_succ_le l) _ (Order.lt_succ_iff.mp (Index.small k))
    obtain ⟨F,d⟩ := diagonal_codes h
    obtain ⟨z⟩ := Index.nonempty (height_reg i).unct.le
    exact (s.matrices l lt lt').maps d z

end Continuum.Preparation.Batch
end
