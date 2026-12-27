import SingularChildren
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

open Recipe

theorem allExact (u a d f : α) (v : α → Obj P)
    (t : (transitive (v u)).atCond p)
    (h : (truth (everyM u a d f) v).atCond p) (r : Z) (y : Obj P)
    (m : Has (v u) p r) (n : (y ∈ᴮ v d).atCond p)
    (w : (bSet.pair (name P r) y ∈ᴮ v f).atCond p) :
    (y =ᴮ val (v a) r).atCond p := by
  induction r using rankWF.induction generalizing p y with
  | h r ih =>
    have a' := allAt _ _ _ h (u := name P r) m
    have b' := allAt _ _ _ a' (u := y) (by exact n)
    rw [truth_imp,imp_at,truth_link] at b'
    have z := b' p le_rfl w
    rw [matchM,t_and,inf_at] at z
    let lift := fun j : α => some (some j)
    let v' := add (add v (name P r)) y
    apply (Internal.eq_iff ..).mpr
    intro x q l
    rw [val_mem]
    constructor
    · intro mem s k
      have le := k.trans l
      obtain ⟨o,i,g,c,e,b,j,s'⟩ := backChild (lift u) (lift a) (lift d) (lift f) (some none)
        none v' (A := r) rfl (Value.down _ le t) (Value.down _ le m)
        (Value.down _ le z.2) (Value.down _ k mem)
      have oe := i.trans le
      have src' := (groundFields t m e).1
      exact ⟨o,i,g,c,e,b,ih _ (childRank e) (Value.down _ oe t) (Value.down _ oe h)
        x (Value.down _ oe src') s' j⟩
    · intro mem
      apply Value.regular
      intro s k
      obtain ⟨o,i,g,c,e,b,j⟩ := mem s k
      have le := i.trans (k.trans l)
      obtain ⟨w',i',x',w'',s',a''⟩ := nextChild (lift u) (lift a) (lift d) (lift f)
        (some none) none v' (A := r) rfl (Value.down _ le t) (Value.down _ le m)
        (Value.down _ le z.1) e b
      have oe := i'.trans le
      have src' := (groundFields t m e).1
      have eq := ih _ (childRank e) (Value.down _ oe t) (Value.down _ oe h)
        x' (Value.down _ oe src') s' a''
      exact ⟨w',i'.trans i,mem_subst (eq_trans eq (eq_flip (Value.down _ i' j)))
        (eq_refl _ _) w''⟩

theorem evalExact (a r x u d f : α) (v : α → Obj P) (e : v r = name P A)
    (h : (truth (evalM a r x u d f) v).atCond p) :
    (v x =ᴮ val (v a) A).atCond p := by
  simp only [evalM,t_and,inf_at,truth_trans,t_mem,truth_link,e] at h
  exact allExact u a d f v h.1 h.2.2.2.2 A (v x) h.2.1 h.2.2.1 h.2.2.2.1

end Singular.Absolute
end
