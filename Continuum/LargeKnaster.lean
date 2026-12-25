import Continuum.IterationCodes
import Continuum.IterationProduct
import Continuum.Size

/-! # The larger Knaster property of the actual finite-support iteration -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set

variable {I X V P : Type} [Preorder P] {T : Trees P I}

theorem roots (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : Delta.FewRoots ℵ₁ V := by
  rw [← succ_aleph0]
  apply Delta.successor_roots le_rfl
  rw [succ_aleph0, ← ch, ← power_mul, mul_eq_self le_rfl]

theorem large_q {L : Set V → RealCode} (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    PairKnaster (ℵ_ 2) (Q L) := by
  rw [← Size.succ_one]
  intro A f big
  obtain ⟨r,t,_,ht,sys,eq⟩ := Q.uniformize (show (ℵ₁ : Cardinal.{0}).IsRegular by rw [← succ_aleph0]; exact isRegular_succ le_rfl) (roots ch) f
    (Order.succ_le_iff.mp big)
  refine ⟨t,Order.succ_le_iff.mpr ht,?_⟩
  intro i hi j hj
  by_cases h : i = j
  · subst j
    exact ⟨_,le_rfl,le_rfl⟩
  exact Q.compatible_over_root ((eq j hj).trans (eq i hi).symm) (sys.2 i hi j hj h)

theorem large_cohen (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (size : #X ≤ ℵ₁) :
    PairKnaster (ℵ_ 2) (Cohen V X) := by
  rw [← Size.succ_one]
  intro A f big
  have inf := aleph0_lt_aleph_one.le
  obtain ⟨r,s,sys,hs⟩ := Delta.large_system (show (ℵ₁ : Cardinal.{0}).IsRegular by rw [← succ_aleph0]; exact isRegular_succ le_rfl) (roots ch)
    (fun i => (f i).supp) (Order.succ_le_iff.mp big)
      fun i => (lt_aleph0_iff_set_finite.mpr (f i).fin).trans_le inf
  obtain ⟨i⟩ := mk_ne_zero_iff.mp ((aleph0_pos.trans_le inf).trans hs).ne'
  let _ := ((f i.val).fin.subset (sys.1 _ i.property)).to_subtype
  have b : #(r → Option X) ≤ ℵ₁ := by
    rw [mk_arrow,lift_id,lift_id]
    apply (power_le_power_right (ListName.option inf size)).trans
    apply (power_le_power_left (aleph0_pos.trans_le inf).ne' mk_le_aleph0).trans
    rw [← ch,← power_mul,mul_eq_self le_rfl]
  obtain ⟨t,sub,ht,eq⟩ := Delta.thin inf s hs (fun j => fun v : r => (f j).val v.val) b
  refine ⟨t,Order.succ_le_iff.mpr ht,?_⟩
  intro j hj k hk
  by_cases e : j = k
  · subst k
    exact ⟨_,le_rfl,le_rfl⟩
  apply Cohen.compat
  intro v hv
  exact congrFun (eq j hj k hk) ⟨v,sys.2 j (sub hj) k (sub hk) e hv⟩


theorem code_compatible {a b : Iteration.Raw T} (h : Compatible a.code b.code) :
    Compatible a b := by
  classical
  obtain ⟨⟨x,y⟩,⟨xa,ya⟩,⟨xb,yb⟩⟩ := h
  let f i := (y.val i).getD (false,Labels.zero,0)
  let w : Iteration.Raw T := ⟨x,_,a.fin.union b.fin,fun i => (f i).1,fun i => (f i).2⟩
  have ext (c : Iteration.Raw T) (l : y ≤ c.code.2) (i : I) (m : i ∈ c.supp) :
      w.Extends c i := by
    have g := l i (by simp [Cohen.supp,Iteration.Raw.code,m])
    have eq : f i = (c.side i,c.node i) := by simp [f,g,Iteration.Raw.code,m]
    change (f i).1 = _ ∧ ((T i _).rel (f i).2 _).atCond x
    rw [eq]
    exact ⟨rfl,(T i _).refl _ _⟩
  exact ⟨w,⟨xa,subset_union_left,ext _ ya⟩,xb,subset_union_right,ext _ yb⟩

theorem large_plan [LinearOrder I] (D : Plan T) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (kn : PairKnaster (ℵ_ 2) P) : PairKnaster (ℵ_ 2) D.Cond := by
  have h := aleph0_lt_aleph_one.le
  have size : #(Bool × Point) ≤ ℵ₁ :=
    ListName.prod h (mk_le_aleph0.trans h)
      (ListName.prod h (mk_ord_toType _).le (mk_le_aleph0.trans h))
  have full : PairKnaster (ℵ_ 2) (Code P I) := PairKnaster.prod kn (large_cohen ch size)
  intro A f big
  obtain ⟨s,sz,pair⟩ := full (fun i => (f i).val.code) big
  refine ⟨s,sz,?_⟩
  intro i hi j hj
  obtain ⟨w,u,v,g,_⟩ := (f i).property.joint (f j).property
    (code_compatible (pair i hi j hj))
  exact ⟨⟨w,g⟩,u,v⟩

end Continuum.Iteration.Prescribe
end
