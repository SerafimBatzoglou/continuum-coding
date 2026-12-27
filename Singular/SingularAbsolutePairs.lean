import SingularPlateauResult
/-! Boolean recovery of ground constituents under arbitrary bounded witnesses. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

theorem allAt (a : α) (f : Language.Matrix (Option α)) (v : α → Obj P)
    (h : (truth (.all a f) v).atCond p) {u : Obj P} (m : (u ∈ᴮ v a).atCond p) :
    (truth f (add v u)).atCond p := by
  rw [truth,all_at] at h
  exact (imp_at ..).mp (h u) p le_rfl m

theorem exAt (a : α) (f : Language.Matrix (Option α)) (v : α → Obj P)
    (h : (truth (Language.Matrix.ex a f) v).atCond p) :
    ∃ q ≤ p, ∃ u, (u ∈ᴮ v a).atCond q ∧ (truth f (add v u)).atCond q := by
  rw [truth_exists] at h
  exact (some_at ..).mp h p le_rfl

theorem pairGround (A B : Z) (p : P) :
    (bSet.pair (name P A) (name P B) =ᴮ name P (pr A B)).atCond p := by
  let F : Language.Matrix Slot := Language.Matrix.pair .k .b .x
  have e := (bounded F (slots (pr A B) A B B) p).mpr
    ((Language.Matrix.eval_pair ..).mpr ((Godel.pair_iff ..).mpr rfl))
  rw [show F = Language.Matrix.pair .k .b .x from rfl,truth_pair] at e
  exact eq_flip e

theorem firstTwo (x y : Obj P) (p : P) : (x ∈ᴮ ({x,y} : Obj P)).atCond p := by
  rw [mem_two]
  exact (show (x =ᴮ x) ≤ (x =ᴮ x) ⊔ (x =ᴮ y) from le_sup_left) p (eq_refl _ _)

theorem lastTwo (x y : Obj P) (p : P) : (y ∈ᴮ ({x,y} : Obj P)).atCond p := by
  rw [mem_two]
  exact (show (y =ᴮ y) ≤ (y =ᴮ x) ⊔ (y =ᴮ y) from le_sup_right) p (eq_refl _ _)

theorem groundParts (m : (bSet.pair x y ∈ᴮ name P C).atCond p) :
    ∃ q ≤ p, ∃ a b, pr a b ∈ C ∧ (x =ᴮ name P a).atCond q ∧ (y =ᴮ name P b).atCond q := by
  obtain ⟨s,l,d,_,e⟩ := (name_mem ..).mp m p le_rfl
  have t := mem_subst (eq_refl _ _) e (lastTwo (P := P) {x} {x,y} s)
  obtain ⟨u,k,c,_,f⟩ := (name_mem ..).mp t s le_rfl
  obtain ⟨v,r,a,_,g⟩ := (name_mem ..).mp
    (mem_subst (eq_refl _ _) f (firstTwo x y u)) u le_rfl
  obtain ⟨w,d',b,_,h⟩ := (name_mem ..).mp
    (mem_subst (eq_refl _ _) f (lastTwo x y u)) v r
  have le := d'.trans (r.trans (k.trans l))
  have ga := Value.down _ d' g
  have pair := eq_trans (pair_of_eq ga h) (pairGround _ _ _)
  exact ⟨w,le,a,b,(at_name ..).mp (mem_subst pair (eq_refl _ _) (Value.down _ le m)),ga,h⟩

structure Room (U : Obj P) (p : P) : Prop where
  down : ∀ {x y : Obj P}, (x ∈ᴮ U).atCond p → (y ∈ᴮ x).atCond p → (y ∈ᴮ U).atCond p
  pair : ∀ {x y : Obj P}, (x ∈ᴮ U).atCond p → (y ∈ᴮ U).atCond p →
    (bSet.pair x y ∈ᴮ U).atCond p

theorem house (d : α) (v : α → Obj P) (h : (truth (houseM d) v).atCond p) : Room (v d) p := by
  rw [houseM,t_and,truth_trans,inf_at] at h
  constructor
  · intro u w m n
    have o := h.1
    rw [transitive,all_at] at o
    exact (imp_at ..).mp ((all_at ..).mp (o u) w) p le_rfl ⟨m,n⟩
  · intro u w m n
    have hit := allAt _ _ _ (allAt _ _ _ h.2 m) n
    apply Value.regular
    intro r l
    obtain ⟨s,k,z,t,j⟩ := exAt _ _ _ (Value.down _ l hit)
    rw [truth_pair] at j
    exact ⟨s,k,mem_subst j (eq_refl _ _) t⟩

theorem Room.parts (h : Room U p) (m : (bSet.pair x y ∈ᴮ U).atCond p) :
    (x ∈ᴮ U).atCond p ∧ (y ∈ᴮ U).atCond p :=
  let a := h.down m (lastTwo (P := P) {x} {x,y} p)
  ⟨h.down a (firstTwo x y p),h.down a (lastTwo x y p)⟩

end Singular.Absolute
end
