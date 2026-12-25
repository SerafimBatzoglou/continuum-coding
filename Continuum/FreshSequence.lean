import Continuum.RowComparison

/-! # Choosing a sequence of forced-distinct reals below one condition -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Iteration.Final Tower.Eval BooleanTest.Game

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {m n : ℕ}
    {F : Language.Matrix (Params m)}

theorem Responds.outside (h : Responds F p) (a : Entry m P) :
    ∃ X : Points 0 → Value P, (((write X).val ∈ᴮ a.val)ᶜ).atCond p := by
  let S : Set P := {q | q ≤ p ∧ ∃ X : Points 0 → Value P,
    (((write X).val ∈ᴮ a.val)ᶜ).atCond q}
  have many : dense p (· ∈ S) := by
    intro q l
    obtain ⟨r,k,y,t⟩ := h (fun _ => a) q l
    have e := local_set (m := 0) (x := (y .fresh).val) t.1.1
    exact ⟨r,k,k.trans l,_,fun s d b =>
      t.1.2 s d (mem_subst (eq_flip (Value.down _ d e)) (eq_refl _ _) b)⟩
  obtain ⟨T,sub,anti,pred⟩ := antichain S
  choose X avoid using (show ∀ t : T, ∃ X : Points 0 → Value P,
    (((write X).val ∈ᴮ a.val)ᶜ).atCond t.val from fun t => (sub t.property).2)
  let Y (i : Points 0) := Value.close fun q =>
    ∃ t : T, q ≤ t.val ∧ (X t i).atCond q
  have eq (t : T) : ((write Y).val =ᴮ (write (X t)).val).atCond t.val := by
    apply set_ext
    intro i q l
    constructor
    · intro g
      apply Value.regular
      intro r k
      obtain ⟨s,v,u,b,c⟩ := g r k
      have e : u = t := Subtype.ext (by
        by_contra ne
        exact anti u.property t.property ne ⟨s,b,v.trans (k.trans l)⟩)
      exact ⟨s,v,e ▸ c⟩
    · exact fun g r k => ⟨r,le_rfl,t,k.trans l,Value.down _ k g⟩
  refine ⟨Y,fun q l g => ?_⟩
  obtain ⟨r,k,b⟩ := many q l
  obtain ⟨t,d,s,u,v⟩ := pred r b
  exact avoid ⟨t,d⟩ s v (mem_subst (Value.down _ v (eq ⟨t,d⟩)) (eq_refl _ _)
    (Value.down _ (u.trans k) g))



theorem Responds.sequence (h : Responds F p) :
    ∃ X : Index m → Points 0 → Value P, ∀ i j, ∀ q ≤ p,
      ((write (X i)).val =ᴮ (write (X j)).val).atCond q → i = j := by
  have nextReal (i : Index m) (g : Set.Iio i → Points 0 → Value P) :
      ∃ Y : Points 0 → Value P, ∀ j, ∀ q ≤ p,
        ¬ ((write Y).val =ᴮ (write (g j)).val).atCond q := by
    have sz : #(Set.Iio i) ≤ base m := by
      rw [← Order.lt_succ_iff,FiniteHeight.succ]
      exact Continuum.Index.small i
    let f (j : Set.Iio i) := (write (g j)).val
    have pack : Packed (base m) (family f) := by
      apply Packed.of_family (aleph0_le_aleph _) _ sz
      intro j
      obtain ⟨I,b,w,u,z⟩ := (write (g j)).property
      exact ⟨I,b.trans (FiniteHeight.mono (Nat.zero_le _)),w,u,z⟩
    obtain ⟨Y,d⟩ := h.outside ⟨_,pack⟩
    exact ⟨Y,fun j q l e => d q l (mem_subst (eq_flip e) (eq_refl _ _) (family_entry f j q))⟩
  choose N hn using nextReal
  let X := wellFounded_lt.fix (C := fun _ : Index m => Points 0 → Value P)
    (fun i g => N i (fun j => g _ j.property))
  have step (i) : X i = N i (fun j => X j.val) := WellFounded.fix_eq _ _ _
  have diff (i j : Index m) (u : j < i) (q : P) (l : q ≤ p) :
      ¬ ((write (X i)).val =ᴮ (write (X j)).val).atCond q := by
    rw [step i]
    exact hn i (fun j => X j.val) ⟨j,u⟩ q l
  refine ⟨X,fun i j q l e => ?_⟩
  rcases lt_trichotomy i j with u|u|u
  · exact (diff j i u q l (eq_flip e)).elim
  · exact u
  · exact (diff i j u q l e).elim

end Continuum.FiniteHeight.Template.Boolean
end
