import SingularActiveAbsolute
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

open Recipe
theorem sourceExact (u a f r y : α) (v : α → Obj P) (e : v r = name P A)
    (t : (transitive (v u)).atCond p) (m : Has (v u) p A)
    (h : (truth (sourceM u a f r y) v).atCond p) :
    ∃ q ≤ p, ∃ s c, pr s c ∈ A ∧ (weight (v a) c).atCond q ∧
      (bSet.pair (name P s) (v y) ∈ᴮ v f).atCond q := by
  obtain ⟨q,l,x,_,b⟩ := exAt _ _ _ h
  obtain ⟨w,k,z,_,g⟩ := exAt _ _ _ b
  rw [t_and,inf_at,t_and,inf_at,truth_link,truth_link] at g
  have n := g.1
  simp only [add_none,add_some,e] at n
  obtain ⟨o,i,s,c,n',e',f'⟩ := groundParts n
  let v' := add (add v (name P s)) (name P c)
  let lift := fun j : α => some (some j)
  have a' : (truth (activeM (lift u) (lift a) none) v').atCond o := by
    apply truth_subst _ (Value.down _ i g.2.1)
    rintro (_|(_|j))
    · exact f'
    · exact e'
    · exact eq_refl _ _
  have le := i.trans (k.trans l)
  have d := (groundFields t m n').2
  have act := (activeExact (lift u) (lift a) none v' (C := c) rfl
    (Value.down _ le t) (Value.down _ le d)).mp a'
  exact ⟨o,le,s,c,n',act,mem_subst (pair_of_eq e' (eq_refl _ _)) (eq_refl _ _)
    (Value.down _ i g.2.2)⟩

theorem nextChild (u a d f r x : α) (v : α → Obj P) (e : v r = name P A)
    (t : (transitive (v u)).atCond p) (m : Has (v u) p A)
    (h : (truth (forwardM u a d f r x) v).atCond p)
    (n : pr B C ∈ A) (fire : (weight (v a) C).atCond p) :
    ∃ q ≤ p, ∃ y, (y ∈ᴮ v x).atCond q ∧ (y ∈ᴮ v d).atCond q ∧
      (bSet.pair (name P B) y ∈ᴮ v f).atCond q := by
  obtain ⟨b,c⟩ := groundFields t m n
  have j := allAt _ _ _ h (u := name P B) b
  have k := allAt _ _ _ j (u := name P C) (by exact c)
  simp only [truth_imp,truth_link,imp_at,add_some,add_none,e] at k
  let v' := add (add v (name P B)) (name P C)
  let lift := fun j : α => some (some j)
  have act := (activeExact (lift u) (lift a) none v' (C := C) rfl t c).mpr fire
  have hit := k p le_rfl (linkIn n p) p le_rfl act
  obtain ⟨q,l,y,m',g⟩ := exAt _ _ _ hit
  rw [t_and,inf_at,t_mem,truth_link] at g
  exact ⟨q,l,y,m',g⟩

theorem backChild (u a d f r x : α) (v : α → Obj P) (e : v r = name P A)
    (t : (transitive (v u)).atCond p) (m : Has (v u) p A)
    (h : (truth (backM u a d f r x) v).atCond p) (n : (y ∈ᴮ v x).atCond p) :
    ∃ q ≤ p, ∃ s c, pr s c ∈ A ∧ (weight (v a) c).atCond q ∧
      (bSet.pair (name P s) y ∈ᴮ v f).atCond q ∧ (y ∈ᴮ v d).atCond q := by
  have j := allAt _ _ _ h n
  rw [t_and,inf_at,t_mem] at j
  obtain ⟨q,l,s,c,b,g,k⟩ := sourceExact (some u) (some a) (some f) (some r)
    none (add v y) e t m j.2
  exact ⟨q,l,s,c,b,g,k,Value.down _ l j.1⟩

end Singular.Absolute
end
