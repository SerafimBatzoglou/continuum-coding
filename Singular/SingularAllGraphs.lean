import SingularValueAbsolute
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

open Recipe

def outputs (a : Obj P) (S : Z) :=
  family fun i : Height.Idx S => val a (Height.enum S i).val
def graph (a : Obj P) (S : Z) := family fun i : Height.Idx S =>
  bSet.pair (name P (Height.enum S i).val) (val a (Height.enum S i).val)

theorem inGraph (a : Obj P) (m : A ∈ B) (p : P) :
    (val a A ∈ᴮ outputs a B).atCond p ∧
    (bSet.pair (name P A) (val a A) ∈ᴮ graph a B).atCond p := by
  obtain ⟨i,e⟩ := (Height.enum B).surjective ⟨A,m⟩
  have h : (Height.enum B i).val = A := congrArg Subtype.val e
  rw [outputs,graph,family_mem,family_mem]
  exact ⟨fun q _ => ⟨q,le_rfl,i,by rw [h]; exact eq_refl _ _⟩,
    fun q _ => ⟨q,le_rfl,i,by rw [h]; exact eq_refl _ _⟩⟩

theorem graphPacked (a : Obj P) (m : Inside B) :
    Packed K (outputs a B) ∧ Packed K (graph a B) := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  refine ⟨Packed.of_family inf _ m.self (fun i => valPacked _ _ (m.mem (Height.enum B i).property)),
    Packed.of_family inf _ m.self ?_⟩
  intro i
  have g := m.mem (Height.enum B i).property
  exact Packed.pair inf (packed inf (by rw [← height]; exact g)) (valPacked _ _ g)

theorem forward (u a d f r x : α) (v : α → Obj P) (tr : B.IsTransitive)
    (hu : v u = name P B) (hd : v d = outputs (v a) B) (hf : v f = graph (v a) B)
    (hr : v r = name P A) (_m : A ∈ B) (eq : (v x =ᴮ val (v a) A).atCond p) :
    (truth (forwardM u a d f r x) v).atCond p := by
  rw [forwardM,allName _ _ _ hu,all_at]
  rintro ⟨s,sm⟩
  rw [allName _ _ _ (U := B) (by exact hu),all_at]
  rintro ⟨c,cm⟩
  let v' := add (add v (name P s)) (name P c)
  let k := fun j : α => some (some j)
  rw [truth_imp,imp_at]
  intro q l n
  have j := (linkName (k r) (some none) none v' (c := A) (B := s) (D := c) hr rfl rfl q).mp n
  rw [truth_imp,imp_at]
  intro w b t
  have hit := (activeAt (k u) (k a) none v' hu (c := c) rfl tr cm w).mp t
  have z := valChild j ((weightAt (v a) c w).mpr hit)
  have z' := mem_subst (eq_refl _ _) (eq_flip (Value.down _ (b.trans l) eq)) z
  apply witnessAt _ _ _ (val (v a) s) (by exact z')
  simp only [t_and,t_mem,truth_link,inf_at,add_some,add_none,hd,hf]
  exact inGraph _ sm w

theorem backward (u a d f r x : α) (v : α → Obj P) (tr : B.IsTransitive)
    (hu : v u = name P B) (hd : v d = outputs (v a) B) (hf : v f = graph (v a) B)
    (hr : v r = name P A) (m : A ∈ B) (eq : (v x =ᴮ val (v a) A).atCond p) :
    (truth (backM u a d f r x) v).atCond p := by
  rw [backM,truth,all_at]
  intro y
  apply (imp_at ..).mpr
  intro q l n
  have e := mem_subst (eq_refl _ _) (Value.down _ l eq) n
  apply Value.regular
  intro w k
  obtain ⟨o,i,s,c,j,b,g⟩ := (val_mem ..).mp e w k
  obtain ⟨sm,cm⟩ := fields tr (tr _ m j)
  have ent := inGraph (v a) sm o
  refine ⟨o,i,?_⟩
  rw [t_and,inf_at,t_mem,add_some,add_none,hd]
  refine ⟨mem_subst (eq_flip g) (eq_refl _ _) ent.1,?_⟩
  unfold sourceM
  apply witnessAt _ _ _ (name P s) (by simp only [add_some,hu]; exact inside sm o)
  apply witnessAt _ _ _ (name P c) (by simp only [add_some,hu]; exact inside cm o)
  let v' := add (add (add v y) (name P s)) (name P c)
  let lift := fun j : α => some (some (some j))
  simp only [t_and,inf_at,truth_link,add_some,add_none,hr,hf]
  exact ⟨linkIn j o,(activeAt (lift u) (lift a) none v' hu (c := c) rfl tr cm o).mpr
    ((weightAt ..).mp b),mem_subst (pair_of_eq (eq_refl _ _) (eq_flip g)) (eq_refl _ _) ent.2⟩

end Singular.Absolute
end
