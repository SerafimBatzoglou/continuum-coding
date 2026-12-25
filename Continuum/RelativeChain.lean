import Continuum.CompositeExclusion

/-! # The relative ccc composes and lifts the larger ground chain condition -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}
variable {L : LabelsAt P V}

variable (E : LocalLevels B X Y R)
open Tags

variable {T : Type} [Preorder T] {α : Cardinal.{0}} {ρ : Projection T R}

theorem compose_cc (h : π.QuotientCC α) (k : ρ.QuotientCC α) :
    (compose ρ π).QuotientCC α := by
  intro p X active bad
  let U (i : Index α) (x : T) := pull π (X i x) ⊓ cone (ρ.proj x)
  let bound (s : R) (a : Index α) :=
    ∀ r ≤ s, ∀ i x, (U i x).atCond r → i < a
  let S := {s : R | ∃ a, bound s a}
  have dense (s : R) (l : π.proj s ≤ p) : ∃ t ≤ s, t ∈ S := by
    refine k s U (fun _ _ _ _ m => m.2) ?_
    intro r d i j ne x y a b z u v e
    obtain ⟨t,f,g⟩ := e _ le_rfl
    have le := π.mono f
    exact bad _ (le.trans ((π.mono d).trans l)) i j ne x y
      (Value.down _ le a.1) (Value.down _ le b.1) z u v
        (le_cone.mp (cone_below (π.mono g)))
  obtain ⟨D,sub,anti,pred⟩ := antichain S
  choose a ha using fun s : D => (show ∃ i, bound s.val i from sub s.property)
  let Y (i : Index α) (s : R) := cone (π.proj s) ⊓
    Value.const P (∃ m : s ∈ D, a ⟨s,m⟩ = i)
  obtain ⟨q,d,γ,cap⟩ := h p Y (fun _ _ _ _ m => m.1) (by
    intro r _ i j ne x y u v z zx zy _
    obtain ⟨hx,rfl⟩ := u.2
    obtain ⟨hy,rfl⟩ := v.2
    exact anti hx hy (fun e => ne (congrArg a (Subtype.ext e))) ⟨z,zx,zy⟩)
  refine ⟨q,d,γ,?_⟩
  intro r e i x hit
  obtain ⟨b,f,g⟩ := active _ (e.trans d) i x hit _ le_rfl
  obtain ⟨s,l,m⟩ := π.lift (ρ.proj x) b g
  obtain ⟨t,k,v⟩ := dense s (m.trans (f.trans (e.trans d)))
  obtain ⟨u,hu,w,j,n⟩ := pred t v
  have ws := j.trans k
  have wr := (π.mono ws).trans (m.trans f)
  have wi : i < a ⟨u,hu⟩ := ha _ w n i x
    ⟨(X i x).down wr hit,le_cone.mp (cone_below (ws.trans l))⟩
  exact wi.trans (cap _ (wr.trans e) _ u ⟨le_cone.mp (cone_below (π.mono n)),hu,rfl⟩)

theorem separated_intervals (f : Kappa → Kappa) :
    ∃ b : Mu → Kappa, ∀ i j, i < j → f (b i) < b j := by
  choose next lt using fun (i : Mu) (g : Iio i → Kappa) =>
    regular_kappa.strict_bound ((Index.small i).trans_le Size.aleph12) (f ∘ g)
  let b := wellFounded_lt.fix (C := fun _ : Mu => Kappa)
    (fun i prev => next i (fun j => prev j.val j.property))
  have eq (i) : b i = next i (fun j => b j.val) := WellFounded.fix_eq _ _ _
  exact ⟨b,fun i j l => (lt j _ ⟨i,l⟩).trans_eq (eq j).symm⟩



theorem lift_large_cc (h : π.QuotientCC ℵ₁) (cc : ChainCondition (ℵ_ 2) P)
    (top : ∃ a : P, ∀ t, t ≤ a) : ChainCondition (ℵ_ 2) R := by
  obtain ⟨a,le⟩ := top
  intro f
  by_contra! no
  have big : ℵ₁ < #Kappa := by
    rw [show #Kappa = ℵ_ 2 from mk_ord_toType _,← Size.succ_one]
    exact Order.lt_succ _
  obtain ⟨q,_,many⟩ := many_above cc big (π.proj ∘ f) (fun i => le _)
  have dense (k : Kappa) (p : P) (l : p ≤ q) :
      ∃ r ≤ p, ∃ j ≥ k, r ≤ π.proj (f j) := by
    let U := {i | Compatible p (π.proj (f i))}
    have ex : ∃ i : U, k ≤ i.val := by
      by_contra! bad
      have sm : #U ≤ #(Iio k) := mk_le_of_injective
        (f := fun i : U => (⟨i.val,bad i⟩ : Iio k))
        (fun _ _ e => Subtype.ext (congrArg (fun x : Iio k => x.val) e))
      exact (many p l).not_ge (sm.trans (Order.lt_succ_iff.mp
        ((Index.small k).trans_eq Size.succ_one.symm)))
    obtain ⟨i,m⟩ := ex
    obtain ⟨r,b,g⟩ := i.property
    exact ⟨r,b,i.val,m,g⟩
  have interval (k : Kappa) :
      ∃ t : Kappa, ∀ p ≤ q, ∃ r ≤ p, ∃ j, k ≤ j ∧ j < t ∧ r ≤ π.proj (f j) := by
    let S := {r | ∃ j ≥ k, r ≤ π.proj (f j)}
    obtain ⟨D,sub,anti,pred⟩ := antichain S
    choose j m g using fun x : D => (show ∃ j ≥ k, x.val ≤ π.proj (f j) from sub x.property)
    obtain ⟨t,b⟩ := regular_kappa.strict_bound (cc.thin anti) j
    refine ⟨t,fun p l => ?_⟩
    obtain ⟨r,d,z⟩ := dense k p l
    obtain ⟨x,v,u,e,w⟩ := pred r z
    exact ⟨u,e.trans d,_,m ⟨x,v⟩,b _,w.trans (g ⟨x,v⟩)⟩
  choose t hit using interval
  obtain ⟨b,sep⟩ := separated_intervals t
  let X (i : Mu) (x : R) := cone (π.proj x) ⊓ Value.const P
    (∃ j, b i ≤ j ∧ j < t (b i) ∧ x = f j)
  obtain ⟨r,l,k,cap⟩ := h q X (fun _ _ _ _ g => g.1) (by
    intro p _ i j ne x y u v z zx zy _
    obtain ⟨c,k,m,rfl⟩ := u.2
    obtain ⟨d,e,g,rfl⟩ := v.2
    apply no c d _ ⟨z,zx,zy⟩
    rcases ne.lt_or_gt with lt|lt
    · exact ((m.trans (sep _ _ lt)).trans_le e).ne
    · exact ((g.trans (sep _ _ lt)).trans_le k).ne')
  obtain ⟨s,d,j,e,u,g⟩ := hit (b k) r l
  exact lt_irrefl _ (cap s d k (f j) ⟨le_cone.mp (cone_below g),j,e,u,rfl⟩)

end Continuum.Iteration.Prescribe
end
