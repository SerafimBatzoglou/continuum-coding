import SingularAllNames
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

open Recipe

theorem transDown (t : (transitive U).atCond p) (m : (x ∈ᴮ U).atCond p)
    (n : (y ∈ᴮ x).atCond p) : (y ∈ᴮ U).atCond p := by
  rw [transitive,all_at] at t
  exact (imp_at ..).mp ((all_at ..).mp (t x) y) p le_rfl ⟨m,n⟩

theorem transParts (t : (transitive U).atCond p) (m : (bSet.pair x y ∈ᴮ U).atCond p) :
    (x ∈ᴮ U).atCond p ∧ (y ∈ᴮ U).atCond p :=
  let a := transDown t m (lastTwo (P := P) {x} {x,y} p)
  ⟨transDown t a (firstTwo x y p),transDown t a (lastTwo x y p)⟩

theorem groundFields (t : (transitive U).atCond p) (m : Has U p C) (n : pr A B ∈ C) :
    Has U p A ∧ Has U p B := transParts t (transDown t m (linkIn n p))

theorem activeExact (u a c : α) (v : α → Obj P)
    (s : v c = name P C) (t : (transitive (v u)).atCond p)
    (m : Has (v u) p C) : (truth (activeM u a c) v).atCond p ↔ (weight (v a) C).atCond p := by
  rw [weightAt]
  let lift := fun t : α => some (some t)
  constructor
  · intro h b d n
    obtain ⟨e,f⟩ := groundFields t m n
    have r := allAt _ _ _ h (u := name P b) e
    have r' := allAt _ _ _ r (u := name P d) (by exact f)
    let v' := add (add v (name P b)) (name P d)
    rw [truth_imp,truth_link,imp_at] at r'
    have z := r' p le_rfl (by simp only [add_some,add_none,s]; exact linkIn n p)
    rw [fireVal _ _ _ v' (B := b) (D := d) rfl rfl] at z
    exact z
  · intro h
    rw [activeM,truth,all_at]
    intro x
    apply (imp_at ..).mpr
    intro q l _
    rw [truth,all_at]
    intro y
    apply (imp_at ..).mpr
    intro r k _
    rw [truth_imp,truth_link,imp_at]
    intro w i n
    simp only [add_some,add_none,s] at n
    apply Value.regular
    intro z j
    obtain ⟨o,g,b,d,bm,eq,eq'⟩ := groundParts (Value.down _ j n)
    refine ⟨o,g,?_⟩
    let v' := add (add v (name P b)) (name P d)
    have good : (truth (fireM (lift a) (some none) none) v').atCond o := by
      rw [fireVal _ _ _ _ (B := b) (D := d) rfl rfl]
      exact Value.down _ (g.trans (j.trans (i.trans (k.trans l)))) (h _ _ bm)
    apply truth_subst _ good
    rintro (_|(_|a'))
    · exact eq_flip eq'
    · exact eq_flip eq
    · exact eq_refl _ _

end Singular.Absolute
end
