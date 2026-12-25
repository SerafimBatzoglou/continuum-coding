import Continuum.ReverseBlock

/-! # Cardinal bounds on arbitrary names for the short ordinal list -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Iteration.Final Tower.Eval BooleanTest.Game

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {m n : ℕ}
    {F : Language.Matrix (Params m)}
open Language.Matrix (add)
variable {α : Type} {v : α → Obj P} {a : Fin (m+1) → α} {b : Fin m → α}

theorem list_bound (lev : FiniteLevels P) {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    {α β : Ordinal.{0}} (size : β.card ≤ κ) {f : Obj P}
    (h : (inj (ground P α) (ground P β) f).atCond p) : α.card ≤ κ := by
  obtain ⟨e⟩ : Nonempty (β.ToType ↪ Continuum.Index κ) := (le_def _ _).mp
    (((mk_toType _).le.trans size).trans_eq (mk_ord_toType _).symm)
  by_contra! big
  have le := ord_le.mpr (Order.succ_le_iff.mpr big)
  let μ := Order.succ κ
  let pts (ij : Continuum.Index μ × β.ToType) :=
    bSet.pair (slot P ij.1) (slot P (e ij.2))
  let vals (ij : Continuum.Index μ × β.ToType) :=
    bSet.pair (slot P ij.1) (below P β ij.2) ∈ᴮ f
  let F := bSet.mk _ pts vals
  have u := h.2
  simp only [functional,distinct,all_at,imp,imp_at,inf_at,and_imp] at u
  apply lev.barrier κ inf F p
  constructor
  · intro x q l m r k
    rw [ground_eq] at m
    obtain ⟨s,b,i,a⟩ := (family_mem ..).mp m r k
    have lt := i.toOrd.property.trans_le le
    have g := (imp_at ..).mp ((all_at ..).mp h.1 (slot P i)) s (b.trans (k.trans l))
      (mem_lt lt s)
    obtain ⟨t,c,y,d,w⟩ := (some_at ..).mp g s le_rfl
    rw [ground_eq] at d
    obtain ⟨v,j,o,hv⟩ := (family_mem ..).mp d t le_rfl
    have val : (vals (i,o)).atCond v :=
      mem_subst (pair_of_eq (eq_refl _ _) hv) (eq_refl _ _) (Value.down _ j w)
    exact ⟨v,j.trans (c.trans b),e o,mem_subst
      (pair_of_eq (eq_flip (Value.down _ (j.trans c) a)) (eq_refl _ _))
      (eq_refl _ _) (entry_mem F (i,o) val)⟩
  · intro x y i q l _ _ hx hy
    apply Value.regular
    intro r k
    obtain ⟨s,b,⟨a,j⟩,g,ex⟩ := (raw_member ..).mp hx r k
    obtain ⟨t,c,⟨a',j'⟩,g',ey⟩ := (raw_member ..).mp hy s (b.trans k)
    have eq : j = j' := e.injective ((slot_eq (SmallName.pair_eq ex).2).symm.trans (slot_eq (SmallName.pair_eq ey).2))
    subst j'
    have f' := u (slot P a) (slot P a') (below P β j) t (c.trans (b.trans (k.trans l)))
      (mem_lt j.toOrd.property t) t le_rfl
      (mem_lt (a.toOrd.property.trans_le le) t)
      (mem_lt (a'.toOrd.property.trans_le le) t)
      (Value.down _ c g) g'
    exact ⟨t,c.trans b,eq_trans (Value.down _ c (SmallName.pair_eq ex).1)
      (eq_trans f' (eq_flip (SmallName.pair_eq ey).1))⟩

theorem level_bounds (cap : Collects (base m) P) (h : (truth (FiniteHeight.check a b) v).atCond p)
    (last : (v (a (Fin.last m)) =ᴮ topSet P m).atCond p) (i : Fin (m+1)) :
    (v (a i) ∈ᴮ domain (base m) P).atCond p := by
  induction i using Fin.reverseInduction with
  | last =>
    exact mem_subst (eq_flip last) (eq_refl _ _)
      ((levels_small (Fin.last m)).in_domain (aleph0_le_aleph _) cap le_rfl p)
  | cast i ih =>
    rw [FiniteHeight.check,truth,inf_at,every_truth] at h
    exact domain_transitive (aleph0_le_aleph _) cap p _ _ p le_rfl ih (h.2 i).2.1



theorem anchor_zero (cap : Collects (base m) P) (h : (truth (FiniteHeight.check a b) v).atCond p)
    (last : (v (a (Fin.last m)) =ᴮ topSet P m).atCond p) :
    (v (a 0) =ᴮ levels P m 0).atCond p := by
  classical
  have sz := level_bounds cap h last 0
  rw [FiniteHeight.check,truth] at h
  apply Value.regular
  intro q l
  obtain ⟨r,k,w,s,e⟩ := small_local (aleph0_le_aleph _) sz q l
  let u := Function.update v (a 0) w
  have eq : u (a 0) = w := Function.update_self ..
  have H : (truth (Language.Matrix.omega (a 0)) u).atCond r := by
    apply truth_subst _ (Value.down _ (k.trans l) h.1)
    intro j
    by_cases d : j = a 0
    · rw [d,eq]; exact e
    · rw [show u j = v j from Function.update_of_ne d ..]; exact eq_refl _ _
  rw [truth_omega _ _ (aleph0_le_aleph _) cap (eq.symm ▸ s),eq] at H
  rw [levels,Fin.val_zero,base0,ord_aleph0]
  exact ⟨r,k,eq_trans e H⟩

theorem list_upper (lev : FiniteLevels P) (cap : Collects (base m) P) (h : (truth (FiniteHeight.check a b) v).atCond p)
    (last : (v (a (Fin.last m)) =ᴮ topSet P m).atCond p) (i : Fin (m+1)) :
    dense p fun q => ∃ o ≤ (base i.val).ord, (v (a i) =ᴮ ground P o).atCond q := by
  induction i using Fin.induction with
  | zero => exact fun q l => ⟨q,le_rfl,_,le_rfl,Value.down _ l (anchor_zero cap h last)⟩
  | succ j ih =>
    intro q l
    obtain ⟨r,k,o,le,e⟩ := ih q l
    have sz := level_bounds cap h last j.succ
    rw [FiniteHeight.check,truth,inf_at,every_truth] at h
    have g := h.2 j
    rw [truth,truth_ordinal,truth,list_truth] at g
    have ord := small_ord (aleph0_le_aleph _) cap _ ((Internal.ordinal_iff ..).mp g.1) sz
    obtain ⟨s,u,t,_,d⟩ := (mem_ground ..).mp ord r (k.trans l)
    refine ⟨s,u.trans k,t,?_,d⟩
    by_contra! gt
    have mem := mem_subst (eq_refl _ _) (eq_flip d) (mem_lt gt s)
    have G := (imp_at ..).mp ((all_at ..).mp g.2.2 _) s (u.trans (k.trans l)) mem
    obtain ⟨w,z,f,_,c⟩ := (some_at ..).mp G s le_rfl
    have bnd := list_bound lev (aleph0_le_aleph _) ((Ordinal.card_le_card le).trans_eq
      (card_ord _)) (inj_subst (eq_refl _ _) (Value.down _ (z.trans u) e) c)
    rw [card_ord] at bnd
    exact (FiniteHeight.strict (Nat.lt_succ_self j.val)).not_ge bnd



/-- Only the last cardinal is supplied. No assumption of an honest list
or of a small ambient witness is made. -/
theorem sole_value (lev : FiniteLevels P) (cap : Collects (base m) P) (h : (truth (FiniteHeight.check a b) v).atCond p)
    (last : (v (a (Fin.last m)) =ᴮ topSet P m).atCond p) (i : Fin (m+1)) :
    (v (a i) =ᴮ levels P m i).atCond p := by
  induction i using Fin.reverseInduction with
  | last => exact last
  | cast j ih =>
    by_cases hj : j.val = 0
    · rw [show j.castSucc = 0 from Fin.ext hj]
      exact anchor_zero cap h last
    have lt : ℵ₀ < base j.val := by
      rw [← base0]
      exact FiniteHeight.strict (Nat.pos_of_ne_zero hj)
    apply Value.regular
    intro q l
    obtain ⟨r,k,o,bnd,e⟩ := list_upper lev cap h last j.castSucc q l
    have mem := mem_subst (eq_refl _ _) (eq_flip ih)
      (mem_lt (ord_strictMono (FiniteHeight.strict (Nat.lt_succ_self j.val))) p)
    rw [FiniteHeight.check,truth,inf_at,every_truth] at h
    have g := h.2 j
    rw [truth,truth,list_truth] at g
    have u := (imp_at ..).mp ((all_at ..).mp g.2.2 _) p le_rfl mem
    obtain ⟨s,d,_,_,c⟩ := (some_at ..).mp u r (k.trans l)
    have L := list_bound lev (le_max_left ℵ₀ o.card) (le_max_right _ _)
      (inj_subst (eq_refl _ _) (Value.down _ d e) c)
    rw [card_ord] at L
    have eq : o = (base j.val).ord :=
      le_antisymm bnd (ord_le.mpr ((le_max_iff.mp L).resolve_left lt.not_ge))
    rw [eq] at e
    exact ⟨r,k,e⟩

end Continuum.FiniteHeight.Template.Boolean
end
