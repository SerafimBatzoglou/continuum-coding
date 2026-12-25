import Continuum.RelativeDelta

/-! # Predensity of the finite petals for every possible label order -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}
variable {L : LabelsAt P V}

namespace Whole

def uniform (s : I → Raw V X Y) (base : Raw V X Y) :=
  (∀ i, s i ≤ base) ∧ ∀ K : Set V → RealCode,
    Continuum.Frequent (fun i => castLevel K (s i)) univ (castLevel K base)

theorem uniformize (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (big : ℵ₁ < #I) (s : I → Raw V X Y) :
    ∃ (J : Type) (f : J ↪ I) (base : Raw V X Y), ℵ₁ < #J ∧ uniform (s ∘ f) base := by
  have roots (W : Type) : Delta.FewRoots ℵ₁ W := by
    rw [← succ_aleph0]
    apply Delta.successor_roots le_rfl
    rw [succ_aleph0,← ch,← power_mul,mul_eq_self le_rfl]
  obtain ⟨r,t,x,bt,sys⟩ := Q.uniformize isRegular_aleph_one (roots V) (fun i => (s i).1.1) big
  let u (i : t) := ((s i.val).1.2,(s i.val).2)
  obtain ⟨v,b,bv,ub,fr⟩ := Thins.prod (Cohen.thins isRegular_aleph_one (roots X))
    (Cohen.thins isRegular_aleph_one (roots Y)) u bt
  let f : v ↪ I := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  refine ⟨v,f,((x,b.1),b.2),bv,?_,?_⟩
  · intro i
    have k := ub i.val i.property
    have h : (s (f i)).1.1 ≤ x := by
      rw [← sys.2 (f i) i.val.property]
      exact Q.le_restrict _ _
    exact ⟨⟨h,k.1⟩,k.2⟩
  · intro K D _ inf p l
    let q (i : I) := retype K (s i).1.1
    have h : Q.Uniform q r t (retype K x) :=
      ⟨sys.1,fun i hi => congrArg (retype K) (sys.2 i hi)⟩
    have k : (p.1.2,p.2) ≤ b := ⟨l.1.2,l.2⟩
    have few := fr.exceptions k
    let bad := {i : v | ¬ Compatible (p.1.2,p.2) (u i.val)}
    have fin : bad.Finite := (few.preimage Subtype.val_injective.injOn).subset
      fun i hi => ⟨i.property,hi⟩
    have sub : f '' (D \ bad) ⊆ t := by
      rintro _ ⟨i,_,rfl⟩
      exact i.val.property
    obtain ⟨_,⟨i,di,rfl⟩,w,a,c⟩ := h.predense sub
      ((inf.sdiff fin).image f.injective.injOn) _ l.1.1
    obtain ⟨z,d,e⟩ := show Compatible (p.1.2,p.2) (u i.val) from not_not.mp di.2
    exact ⟨i,di.1,((w,z.1),z.2),⟨⟨a,d.1⟩,d.2⟩,⟨c,e.1⟩,e.2⟩

end Whole



open Tags

theorem Whole.schedule {j : Mu} {s : I → Raw V X Y} {base : Raw V X Y}
    (u : Whole.uniform s base) (L : LabelsAt P V) (p : P) (g : (Slot j × ℕ) ↪ I)
    (color : Mu × Mu) {edge : Triples (Slot j × ℕ)}
    (cross : ∀ b b₁ b₂, Presentation.K (rep j) b b₁ b₂ → ∀ n m l, edge (b,n) (b₁,m) (b₂,l)) :
    Nonempty (Schedule j edge (fun _ => color) (fun x => Whole.atBase L p (s (g x)))) := by
  refine ⟨⟨Function.Embedding.refl _,Whole.atBase L p base,color,fun _ _ => rfl,
    fun _ _ => Whole.below le_rfl (u.1 _),?_,cross⟩⟩
  intro b t l
  let K := known L t.1.1.first
  let f (n : ℕ) := g (b,n)
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.snd (g.injective h)
  have d : Whole.castLevel K (Whole.flat t) ≤ Whole.castLevel K base :=
    ⟨⟨l.1.1.2,l.1.2⟩,l.2⟩
  obtain ⟨_,⟨n,rfl⟩,v,m,h⟩ := u.2 K _ (subset_univ _) (infinite_range_of_injective inj) _ d
  exact ⟨n,Whole.atBase L t.1.1.first (Whole.castLevel (fun _ => ∅) v),
    ⟨⟨⟨le_rfl,m.1.1⟩,m.1.2⟩,m.2⟩,⟨⟨l.1.1.1,h.1.1⟩,h.1.2⟩,h.2⟩

theorem mapped_below {T : Type} [Preorder T] (F : Map T P)
    {j : Mu} {edge : I → I → I → Value P} {d : I → Mu × Mu} {s : I → T}
    {H : Triples I} (sch : Schedule j H d s)
    (base : (F (cone sch.base)).atCond p)
    {color : I → Mu → Value P} (dec : ∀ i, F (cone (s i)) ≤ color i (d i).1)
    (low : ∀ a b c, H a b c → (edge a b c).atCond p) :
    CopyAt (Presentation.K (rep j)) edge color p := by
  let checked (a b c : I) := Value.const P (H a b c)
  obtain ⟨v,f,h,k,m,w⟩ := mapped_rows F sch base dec (edge := checked) (fun _ _ _ e _ => e)
  exact ⟨v,f,h,k,m,fun _ _ _ _ _ _ r l E a b c =>
    Value.down _ l (low _ _ _ (w _ _ _ _ _ _ r l E a b c))⟩

end Continuum.Iteration.Prescribe
end
