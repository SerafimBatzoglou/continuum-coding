import OmegaAD.Splice

/-! The delta-system argument is simultaneous with every fixed right
factor. No cofinality hypothesis on the length is needed here. -/
noncomputable section
namespace OmegaAD.FS
open Continuum Forcing Selection Set Cardinal
variable {S : Rules} {A : Set J} {R : Type} [Preorder R]

theorem cc_empty (S : Rules) (h : ChainCondition ℵ₁ R) :
    ChainCondition ℵ₁ (Stage S ∅ × R) := by
  intro f
  obtain ⟨i,j,n,x,a,b⟩ := h (fun i => (f i).2)
  have l (k : I) : empty S ∅ ≤ (f k).1 := by
    intro u m
    exact False.elim ((f k).1.property.2 ⟨u,m,rfl⟩)
  exact ⟨i,j,n,(empty S ∅,x),⟨l i,a⟩,⟨l j,b⟩⟩

theorem bound (init : IsLowerSet A) (base : ChainCondition ℵ₁ R)
    (ih : ∀ i ∈ A, ChainCondition ℵ₁ (Stage S (Iic i) × R))
    (r : Set J) (u : r ⊆ A) (v : r.Finite) :
    ∃ B : Set J, r ⊆ B ∧ B ⊆ A ∧ IsLowerSet B ∧ ChainCondition ℵ₁ (Stage S B × R) := by
  classical
  rcases r.eq_empty_or_nonempty with e|⟨j,h⟩
  · subst r
    exact ⟨∅,subset_rfl,empty_subset _,fun _ _ _ k => k.elim,cc_empty S base⟩
  · let n : v.toFinset.Nonempty := ⟨j,v.mem_toFinset.mpr h⟩
    let i := v.toFinset.max' n
    have m : i ∈ A := u (v.mem_toFinset.mp (Finset.max'_mem _ _))
    exact ⟨Iic i,fun _ k => Finset.le_max' _ _ (v.mem_toFinset.mpr k),
      fun _ k => init k m,IsLowerSet.Iic i,ih i m⟩

theorem cc_limit (init : IsLowerSet A) (base : ChainCondition ℵ₁ R)
    (ih : ∀ i ∈ A, ChainCondition ℵ₁ (Stage S (Iic i) × R)) :
    ChainCondition ℵ₁ (Stage S A × R) := by
  intro f
  obtain ⟨r,t,d,g⟩ := Delta.finite_system (fun j => dom (f j).1.val)
    (aleph0_lt_aleph_one.trans_eq (mk_ord_toType _).symm) (fun _ => finite _)
  obtain ⟨a⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans g).ne'
  have u := d.1 a.val a.property
  obtain ⟨B,s,b,lo,h⟩ := bound init base ih r (u.trans (f a).1.property.2) ((finite _).subset u)
  let π := project S b lo
  obtain ⟨i,j,n,⟨w,x⟩,l,m⟩ := h.many (fun i : t => (π.proj (f i).1,(f i).2))
    (aleph_one_le_iff.mpr g)
  have ne : i.val ≠ j.val := fun z => n (Subtype.ext z)
  obtain ⟨y,k,v,_⟩ := splice (f i).1 (f j).1 w b
    ((d.2 i.val i.property j.val j.property ne).trans s) l.1 m.1
  exact ⟨i,j,ne,(y,x),⟨k,l.2⟩,⟨v,m.2⟩⟩

theorem cc_left {P : Type} [Preorder P] [Nonempty R] (h : ChainCondition ℵ₁ (P × R)) :
    ChainCondition ℵ₁ P := by
  intro f
  obtain ⟨i,j,n,x,l,m⟩ := h (fun i => (f i,Classical.arbitrary R))
  exact ⟨i,j,n,x.1,l.1,m.1⟩

end OmegaAD.FS
