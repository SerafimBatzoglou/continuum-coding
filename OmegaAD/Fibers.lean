import OmegaAD.ProjectRange

/-! Internal size comparison below every condition on which a
given fiber is inhabited. No global selection of witnesses is made. -/
noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Projection.BV
open Continuum Value Language Logic Forcing SmallName SmallName.Internal Model Space bSet
variable {P : Type} [Preorder P] [Nonempty P] {p : P} {k : ℕ}
  {X Y b h : Obj P} {C : Bits} {e : Table}

theorem graphAt (z k : Obj P) (H : Forcing.Name P → Forcing.Name P)
    (locality : ∀ a b, Equal a b ≤ Equal (H a) (H b))
    (cover : ∀ x q, q ≤ p → (x ∈ᴮ z).atCond q →
      ∃ A : Forcing.Name P, (write A ∈ᴮ k).atCond q ∧ (x =ᴮ write (H A)).atCond q) :
    (Internal.compare z k).atCond p := by
  let a (A : Forcing.Name P) := bSet.pair (write (H A)) (write A)
  apply le_cone.mp
  apply le_iSup_of_le (SmallName.family a)
  rw [le_cone]
  simp only [Internal.total,functional,distinct,inf_at,all_at,imp,imp_at,some_at,and_imp]
  constructor
  · intro x q h m r l
    obtain ⟨A,g,t⟩ := cover x r (l.trans h) (Value.down _ l m)
    exact ⟨r,le_rfl,write A,g,mem_subst (pair_of_eq (eq_flip t) (eq_refl _ _))
      (eq_refl _ _) (family_entry a A r)⟩
  · intro x y i q _ _ r _ _ _ v w
    apply Value.regular
    intro s l
    obtain ⟨t,g,A,e⟩ := (family_mem ..).mp v s l
    obtain ⟨o,n,B,u⟩ := (family_mem ..).mp w t (g.trans l)
    obtain ⟨ex,eu⟩ := pair_eq e
    obtain ⟨ey,ev⟩ := pair_eq u
    have j : (write A =ᴮ write B).atCond o := eq_trans (eq_flip (Value.down _ n eu)) ev
    have r := eq_write.mpr (locality A B o (eq_write.mp j))
    exact ⟨o,n.trans g,eq_trans (eq_trans (Value.down _ n ex) r) (eq_flip ey)⟩

variable (R : Rel k)

def fiber (b : Obj P) : Obj P :=
  bSet.mk (Forcing.Name P) write (fun A => holds R (write A) ⊓ (get 1 (write A) =ᴮ b))

theorem fiber_mem (b X : Obj P) :
    (X ∈ᴮ fiber R b) = (X ∈ᴮ family R P) ⊓ (get 1 X =ᴮ b) := by
  rw [member]
  apply Value.ext
  intro p
  constructor
  · intro m
    apply Value.regular
    intro q l
    obtain ⟨r,t,A,u,y⟩ := (raw_member ..).mp m q l
    exact ⟨r,t,congruent R (eq_flip y) u.1,eq_trans (get_subst _ y) u.2⟩
  · rintro ⟨m,z⟩
    have i := m
    rw [eval] at i
    have y := unpack (Model.subset i.1)
    apply (raw_member ..).mpr
    exact fun q l => ⟨q,le_rfl,trace X,⟨Value.down _ l (congruent R y m),
      Value.down _ l (eq_trans (get_subst _ (eq_flip y)) z)⟩,Value.down _ l y⟩

theorem upper (b : Obj P) : Internal.compare (fiber R b) (powers P) = ⊤ := by
  apply Model.graph _ _ id (fun _ _ => le_rfl)
  intro X p t
  rw [fiber_mem,member,eval] at t
  refine ⟨trace X,?_,unpack (Model.subset t.1.1)⟩
  rw [power_mem]
  exact contained _ _

theorem ad (g : almostDisjoint (familySet P false) = ⊤) :
    almostDisjoint (family R P) = ⊤ := by
  have sub (x : Obj P) : (x ∈ᴮ family R P) ≤ (x ∈ᴮ familySet P false) := by
    rw [member,eval,Model.member]
    exact inf_le_left
  apply top_unique
  intro p m
  have l := g.ge p m
  simp only [almostDisjoint,inf_at,all_at,imp_at] at l ⊢
  exact ⟨fun x q k u => l.1 x q k (sub x q u),
    fun x y q k u => l.2 x y q k ⟨⟨sub x q u.1.1,sub y q u.1.2⟩,u.2⟩⟩

variable (s : CS.Sound P) (d : Designated e C P)
include s d

theorem size (b : Obj P) : rangeValue R b ≤ Moore.Common.sameSize (fiber R b) (powers P) := by
  rw [range_eq R s d]
  intro p m
  refine ⟨(upper R b).ge p trivial,?_⟩
  apply Value.regular
  intro q l
  obtain ⟨r,t,h,k,u⟩ := (some_at ..).mp m.2 q l
  refine ⟨r,t,graphAt _ _ (decode 3) (local_decode 3) ?_⟩
  intro X z g v
  rw [power_mem] at v
  obtain ⟨a,c,y⟩ := extend R s d (Value.down _ (g.trans (t.trans l)) m.1)
    (Value.down _ g k) (Value.down _ g u) (trace X)
  refine ⟨label e C b h (trace X),?_,?_⟩
  · rw [fiber_mem]
    exact ⟨a,c⟩
  · rw [y]
    exact unpack v

end OmegaAD.Projection.BV
