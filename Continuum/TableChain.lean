module

public import Continuum.TableUnion

/-! # The Knaster argument for table conditions at both heights -/

@[expose] public section
namespace Continuum
open Set Cardinal

theorem regular_mu : RegularHeight ℵ₁ := ⟨isRegular_aleph_one, aleph0_lt_aleph_one⟩

theorem succ_mu : Order.succ (ℵ₁ : Cardinal.{0}) = ℵ_ 2 := by
  rw [succ_aleph,one_add_one_eq_two]

theorem regular_kappa : RegularHeight (ℵ_ 2) := by
  rw [← succ_mu]
  exact ⟨isRegular_succ aleph0_lt_aleph_one.le,aleph0_lt_aleph_one.trans_le (Order.le_succ _)⟩

namespace Table.Cond
variable {ρ : Cardinal.{0}} {d : Address ρ → Bool} {I : Type}

theorem bound_cells (h : RegularHeight ρ) : #(Cell ρ) ≤ ρ := by
  have hb : #Bool ≤ ρ := mk_le_aleph0.trans h.unct.le
  have he : #(Index ρ) = ρ := mk_ord_toType _
  have arith := mul_eq_self h.unct.le
  unfold Cell
  simp only [mk_prod, Cardinal.lift_id, he]
  exact (mul_le_mul' le_rfl ((mul_le_mul' le_rfl hb).trans_eq arith)).trans_eq arith

theorem bound_rows (h : RegularHeight ρ) (a : Index ρ) : #(Iic a) < ρ := by
  rw [← Iio_union_right]
  exact (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt h.unct.le (Index.small _)
    (by rw [mk_singleton]; exact one_lt_aleph0.trans h.unct))

def trace (r : Set (Address ρ)) (p : Cond d) : Set (Address ρ × Index ρ) :=
  {u | u.1 ∈ r ∧ u.2 ∈ p.visits u.1}

theorem trace_small (h : RegularHeight ρ) {r : Set (Address ρ)} (hr : #r < ρ) (p : Cond d) :
    #(trace r p) < ρ := by
  have sub : trace r p ⊆ r ×ˢ Iic p.height :=
    fun _ hx => ⟨hx.1,p.below hx.2⟩
  apply (mk_le_mk_of_subset sub).trans_lt
  rw [mk_congr (Equiv.Set.prod _ _), mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt h.unct.le hr (bound_rows h _)

theorem common_rows (h : RegularHeight ρ) (few : ∀ X : Type, Delta.FewRoots ρ X)
    (bits : I → Address ρ → Bool) (p : ∀ i, Cond (bits i)) (big : ρ < #I) :
    ∃ t : Set I, ρ < #t ∧ ∀ i ∈ t, ∀ j ∈ t, (p i).height = (p j).height ∧
      (p i).ink = (p j).ink ∧ ∀ b ∈ (p i).support ∩ (p j).support, (p i).visits b = (p j).visits b := by
  obtain ⟨r,t,sys,sz⟩ := Delta.large_system h.reg (few _) (fun i => (p i).support)
    big (fun i => (p i).few)
  obtain ⟨a,ha⟩ : t.Nonempty := by
    by_contra! no
    simp [no] at sz
  have hr := (mk_le_mk_of_subset (sys.1 a ha)).trans_lt (p a).few
  obtain ⟨u,ut,large,len⟩ := Delta.thin h.unct.le t sz (fun i => (p i).height)
    (mk_ord_toType _).le
  let A : Set (Cell ρ) := univ
  let table (i) : Delta.Roots ρ A := ⟨(p i).ink,subset_univ _,(p i).small⟩
  obtain ⟨v,vu,large',eq⟩ := Delta.thin h.unct.le u large table
    (few _ A (by rw [show A = Set.univ from rfl,mk_univ]; exact bound_cells h))
  let B := r ×ˢ (univ : Set (Index ρ))
  have bsz : #B ≤ ρ := by
    unfold B
    rw [mk_congr (Equiv.Set.prod _ _), mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      mk_univ, show #(Index ρ) = ρ from mk_ord_toType _]
    exact (mul_le_mul' hr.le le_rfl).trans_eq (mul_eq_self h.unct.le)
  let root (i) : Delta.Roots ρ B :=
    ⟨trace r (p i), fun _ hx => ⟨hx.1,mem_univ _⟩, trace_small h hr _⟩
  obtain ⟨w,wv,large'',same⟩ := Delta.thin h.unct.le v large' root (few _ B bsz)
  refine ⟨w,large'',?_⟩
  intro i hi j hj
  have ui := vu (wv hi)
  have uj := vu (wv hj)
  refine ⟨len _ ui _ uj,congrArg Subtype.val (eq _ (wv hi) _ (wv hj)),?_⟩
  intro b hb
  by_cases e : i = j
  · rw [e]
  · have br := sys.2 i (ut ui) j (ut uj) e hb
    ext x
    have tr : trace r (p i) = trace r (p j) := congrArg Subtype.val (same _ hi _ hj)
    simpa [trace,br] using Set.ext_iff.mp tr (b,x)

theorem knaster (h : RegularHeight ρ) (few : ∀ X : Type, Delta.FewRoots ρ X)
    (p : I → Cond d) (big : ρ < #I) :
    ∃ t : Set I, ρ < #t ∧ ∀ i ∈ t, ∀ j ∈ t, Compatible (p i) (p j) := by
  obtain ⟨s,k,e⟩ := common_rows h few (fun _ => d) p big
  refine ⟨s,k,?_⟩
  intro i hi j hj
  obtain ⟨l,a,u⟩ := e i hi j hj
  exact amalgamate h _ _ l a u

theorem successor_knaster {τ : Cardinal.{0}} (inf : ℵ₀ ≤ τ)
    (pow : 2 ^ τ = Order.succ τ) (eq : Order.succ τ = ρ)
    (p : I → Cond d) (big : ρ < #I) :
    ∃ t : Set I, ρ < #t ∧ ∀ i ∈ t, ∀ j ∈ t, Compatible (p i) (p j) := by
  subst ρ
  have h : RegularHeight (Order.succ τ) :=
    ⟨isRegular_succ inf, inf.trans_lt (Order.lt_succ _)⟩
  apply knaster h _ p big
  intro X
  apply Delta.successor_roots inf
  rw [← pow, ← power_mul, mul_eq_self inf]

end Table.Cond
end Continuum
