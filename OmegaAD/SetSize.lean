import OmegaAD.SetObject

/-! The full-size comparison as actual Boolean sets. The graph indexed
by all traces implements a partial surjection in the reverse direction. -/
noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Model
open Continuum SmallName SmallName.Internal Value Logic Forcing bSet
variable {P : Type} [Preorder P] [Nonempty P] {p : P} {on : Bool}
  {x y : Obj P} {A B : Forcing.Name P}

theorem graph (z k : Obj P) (H : Forcing.Name P → Forcing.Name P)
    (locality : ∀ a b, Equal a b ≤ Equal (H a) (H b))
    (cover : ∀ x p, (x ∈ᴮ z).atCond p →
      ∃ A : Forcing.Name P, (write A ∈ᴮ k).atCond p ∧ (x =ᴮ write (H A)).atCond p) :
    Internal.compare z k = ⊤ := by
  let a (A : Forcing.Name P) := bSet.pair (write (H A)) (write A)
  apply top_unique
  intro p _
  apply le_cone.mp
  apply le_iSup_of_le (SmallName.family a)
  rw [le_cone]
  simp only [total,functional,distinct,inf_at,all_at,imp,imp_at,some_at,and_imp]
  constructor
  · intro x q _ m r l
    obtain ⟨A,g,t⟩ := cover x r (Value.down _ l m)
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

abbrev powers (P : Type) [Preorder P] [Nonempty P] : Obj P := bSet.bv_powerset (K P)

theorem power_mem (x : Obj P) : (x ∈ᴮ powers P) = (x ⊆ᴮ K P) := by
  apply Value.ext
  intro p
  rw [powers,← le_cone,mem_powerset_iff,le_cone]

theorem set_size (h : Full (members (P := P) on)) :
    Moore.Common.sameSize (familySet P on) (powers P) = ⊤ := by
  apply inf_eq_top_iff.mpr
  constructor
  · apply graph _ _ id (fun _ _ => le_rfl)
    intro x p m
    rw [member] at m
    have e := subset m
    refine ⟨trace x,?_,unpack e⟩
    rw [power_mem,K,slots]
    have c := (Boolean.pts P).contained (trace x)
    apply (show ⊤ ≤ _ from c.ge)
    trivial
  · obtain ⟨H,l,c⟩ := h
    apply graph _ _ H l
    intro x p m
    rw [power_mem] at m
    obtain ⟨A,u,g⟩ := c (trace x)
    refine ⟨A,?_,?_⟩
    · rw [written,u]
      trivial
    · rw [g]
      exact unpack m

end OmegaAD.Model
