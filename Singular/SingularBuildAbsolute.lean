import SingularStepAbsolute
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

def Total (U F : Obj P) (B : Z) (p : P) :=
  ∀ j ∈ B, ∀ q ≤ p, ∃ r ≤ q, ∃ y, (y ∈ᴮ U).atCond r ∧ (bSet.pair (name P j) y ∈ᴮ F).atCond r

def Prior (U F : Obj P) (A B : Z) (p : P) :=
  ∀ j ∈ B, ∀ q ≤ p, ∀ y, (y ∈ᴮ U).atCond q → (bSet.pair (name P j) y ∈ᴮ F).atCond q →
    (y =ᴮ name P (stage A j)).atCond q

theorem buildExact (d a f b m : α) (v : α → Obj P)
    (e : v a = name P A) (s : v b = name P B)
    (H : ∀ q ≤ p, Room (v d) q) (hn : (v m ∈ᴮ v d).atCond p)
    (total : Total (v d) (v f) B p) (prior : Prior (v d) (v f) A B p)
    (h : (truth (buildM d a f b m) v).atCond p) :
    (v m =ᴮ name P (stage A B)).atCond p := by
  rw [buildM,t_and,inf_at] at h
  apply (Internal.eq_iff ..).mpr
  intro x q l
  constructor
  · intro g
    apply (name_mem ..).mpr
    intro r k
    have u := allAt _ _ _ (Value.down _ (k.trans l) h.2) (Value.down _ k g)
    rw [Recipe.exName _ _ _ (U := B) (by exact s)] at u
    obtain ⟨t,i,⟨j,hj⟩,u⟩ := (some_at ..).mp u r le_rfl
    obtain ⟨w,n,y,b',c⟩ := exAt _ _ _ u
    rw [t_and,inf_at,truth_link] at c
    have le := n.trans (i.trans (k.trans l))
    have eq := prior _ hj _ le y b' c.1
    let v' := add (add (add v x) (name P j)) (name P (stage A j))
    have bound : (name P (stage A j) ∈ᴮ v d).atCond w :=
      mem_subst eq (eq_refl _ _) b'
    have z := (H w le).down (Value.down _ le hn) (Value.down _ (n.trans (i.trans k)) g)
    have c' := c.2
    let lift := fun t : α => some (some (some t))
    have cert : (truth (upperM (lift d) (lift a) none (some (some none))) v').atCond w := by
      apply truth_subst _ c'
      rintro (_|u')
      · exact eq
      · exact eq_refl _ _
    obtain ⟨u',t',z',g',a'⟩ := upper (lift d) (lift a) none (some (some none)) v'
      e rfl (fun u l => H u (l.trans le)) bound z cert
    exact ⟨u',t'.trans (n.trans i),z',stage_mem.mpr ⟨j,hj,g'⟩,a'⟩
  · intro g
    apply Value.regular
    intro r k
    obtain ⟨t,i,z,hz,mz⟩ := (name_mem ..).mp g r k
    obtain ⟨j,hj,a'⟩ := stage_mem.mp hz
    obtain ⟨w,n,y,b',c⟩ := total j hj t (i.trans (k.trans l))
    have le := n.trans (i.trans (k.trans l))
    have eq := prior _ hj _ le y b' c
    have bound : (name P (stage A j) ∈ᴮ v d).atCond w :=
      mem_subst eq (eq_refl _ _) b'
    have c' := mem_subst (pair_of_eq (eq_refl _ _) eq) (eq_refl _ _) c
    have m' : (name P j ∈ᴮ v b).atCond w := by rw [s]; exact inside hj _
    have u := allAt _ _ _ (Value.down _ le h.1) m'
    have u' := allAt _ _ _ u (u := name P (stage A j)) (by exact bound)
    rw [truth_imp,imp_at,truth_link] at u'
    let v' := add (add v (name P j)) (name P (stage A j))
    let lift := fun t : α => some (some t)
    have a'' := lower (lift d) (lift a) none (lift m) v' e rfl
      (fun x l => H x (l.trans le)) bound (Value.down _ le hn) (u' w le_rfl c') a'
    exact ⟨w,n.trans i,mem_subst (eq_flip (Value.down _ n mz)) (eq_refl _ _) a''⟩

end Singular.Absolute
end
