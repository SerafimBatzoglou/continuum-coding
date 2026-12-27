import SingularAbsolutePairs
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

omit [Nonempty P] in
theorem chooseSide {u v : Value P} (h : (u ⊔ v).atCond p) :
    ∃ q ≤ p, u.atCond q ∨ v.atCond q := by
  obtain ⟨r,l,d⟩ := Value.casesAt u p
  rcases d with m|m
  · exact ⟨r,l,.inl m⟩
  · rw [← compl_compl u] at h
    exact ⟨r,l,.inr ((imp_at ..).mp h r l m)⟩

theorem checkedPair (m : (x =ᴮ name P A).atCond p) (n : (y =ᴮ name P B).atCond p) :
    (bSet.pair x y =ᴮ name P (pr A B)).atCond p :=
  eq_trans (pair_of_eq m n) (pairGround ..)

abbrev trio (x y z : Obj P) := bSet.pair (bSet.pair x y) z

theorem checkedTriple (m : (x =ᴮ name P A).atCond p) (n : (y =ᴮ name P B).atCond p)
    (o : (z =ᴮ name P C).atCond p) : (trio x y z =ᴮ name P (tr A B C)).atCond p :=
  checkedPair (checkedPair m n) o

theorem groundTriple (m : (trio x y z ∈ᴮ name P C).atCond p) :
    ∃ q ≤ p, ∃ a b c, tr a b c ∈ C ∧ (x =ᴮ name P a).atCond q ∧
      (y =ᴮ name P b).atCond q ∧ (z =ᴮ name P c).atCond q := by
  obtain ⟨s,l,d,c,w,h,k⟩ := groundParts m
  have a := mem_subst (eq_flip h) (eq_refl _ _) (inside (show d ∈ ({d} : Z) by simp) s)
  obtain ⟨u,e,r,t,j,g,f⟩ := groundParts a
  rw [ZFSet.mem_singleton] at j
  exact ⟨u,e.trans l,r,t,c,by rw [tr,j]; exact w,g,f,Value.down _ e k⟩

theorem tripleHit (d t a b c : α) (v : α → Obj P)
    (h : (truth (tripleIn d t a b c) v).atCond p) :
    (trio (v a) (v b) (v c) ∈ᴮ v t).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨s,k,w,_,e⟩ := exAt _ _ _ (Value.down _ l h)
  rw [t_and,truth_pair,truth_link,inf_at] at e
  exact ⟨s,k,mem_subst (pair_of_eq e.1 (eq_refl _ _)) (eq_refl _ _) e.2⟩

theorem tripleVal (d t a b c : α) (v : α → Obj P)
    (h : (truth (tripleM d t a b c) v).atCond p) :
    (v t =ᴮ trio (v a) (v b) (v c)).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨s,k,w,_,e⟩ := exAt _ _ _ (Value.down _ l h)
  rw [t_and,truth_pair,truth_pair,inf_at] at e
  exact ⟨s,k,eq_trans e.2 (pair_of_eq e.1 (eq_refl _ _))⟩

theorem putTriple (d t a b c : α) (v : α → Obj P)
    (m : (bSet.pair (v a) (v b) ∈ᴮ v d).atCond p)
    (h : (trio (v a) (v b) (v c) ∈ᴮ v t).atCond p) :
    (truth (tripleIn d t a b c) v).atCond p := by
  apply witnessAt _ _ _ _ m
  rw [t_and,truth_pair,truth_link,inf_at]
  exact ⟨eq_refl _ _,h⟩

theorem putValue (d t a b c : α) (v : α → Obj P)
    (m : (bSet.pair (v a) (v b) ∈ᴮ v d).atCond p)
    (h : (v t =ᴮ trio (v a) (v b) (v c)).atCond p) :
    (truth (tripleM d t a b c) v).atCond p := by
  apply witnessAt _ _ _ _ m
  rw [t_and,truth_pair,truth_pair,inf_at]
  exact ⟨eq_refl _ _,h⟩

end Singular.Absolute
end
