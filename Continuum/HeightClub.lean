module

public import Continuum.HeightRank

/-! # The club test in pure bounded membership syntax -/

@[expose] public section
namespace Continuum.FiniteHeight
open Cardinal Language Set
variable {height : ℕ}

theorem club_order_iff {X : Type} [LinearOrder X] (s : Set X) :
    IsClub s ↔ (∀ i, ∃ j, ¬ j < i ∧ j ∈ s) ∧
      ∀ i, ((∃ j, j < i ∧ j ∈ s) ∧
        ∀ j, j < i → ∃ k, j < k ∧ k < i ∧ k ∈ s) → i ∈ s := by
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨j,hj,le⟩ := h.isCofinal i
      exact ⟨j,le.not_gt,hj⟩
    · rintro i ⟨⟨j,lt,hj⟩,approx⟩
      let t := s ∩ Iio i
      have di : DirectedOn (· ≤ ·) t := by
        intro a ha b hb
        rcases le_total a b with l|l
        · exact ⟨b,hb,l,le_rfl⟩
        · exact ⟨a,ha,le_rfl,l⟩
      apply h.dirSupClosed (d := t) inter_subset_left ⟨j,hj,lt⟩ di
      refine ⟨fun _ hx => le_of_lt hx.2,?_⟩
      intro k hk
      by_contra! bad
      obtain ⟨z,l,r,m⟩ := approx k bad
      exact l.not_ge (hk ⟨m,r⟩)
  · rintro ⟨unb,closed⟩
    constructor
    · intro d sub ne _ i lub
      by_contra no
      have below (x) (hx : x ∈ d) : x < i :=
        (lub.1 hx).lt_of_ne (fun eq => no (eq ▸ sub hx))
      obtain ⟨x,hx⟩ := ne
      apply no
      refine closed i ⟨⟨x,below _ hx,sub hx⟩,?_⟩
      intro j lt
      obtain ⟨k,hk,l,_⟩ := lub.exists_between lt
      exact ⟨k,l,below _ hk,sub hk⟩
    · intro i
      obtain ⟨j,hj,m⟩ := unb i
      exact ⟨j,m,le_of_not_gt hj⟩

namespace Codec
universe u
variable {Γ : Type u} {C : Context height Γ} {ρ : Cardinal.{0}} {a : Γ → V height}

/-- The syntax quantifies only over the domain. Arbitrary entries of a
certificate outside that domain are ignored. -/
noncomputable def club (h : ρ ≤ base height) (D : C.Domain (ordinal h).val) (s : C.Ref a) :
    C.Bounded (fun γ => IsClub ((ordinal h).view (a γ))) := by
  let e := (ordinal h).val
  let i := C.last e
  let j := (C.bind e).last e
  let k := ((C.bind e).bind e).last e
  let b := j.inside ((s.up e).up e)
  let l := j.inside (i.up e)
  let unb := D.all ((D.up e).ex (l.neg.and b))
  let pos := (D.up e).ex (l.and b)
  let step := ((j.up e).inside k).and ((k.inside ((i.up e).up e)).and
    (k.inside (((s.up e).up e).up e)))
  let approx := (D.up e).all (l.imp (((D.up e).up e).ex step))
  let closed := D.all ((pos.and approx).imp (i.inside (s.up e)))
  apply (unb.and closed).congr
  intro γ
  simp only [e,ordinal_mem,club_order_iff,view,mem_ofPred_eq]

/-- Existential set certificates and a bounded club check combine into
the same one-witness form as all other decoder requests. -/
noncomputable def someClub (h : ρ ≤ base height) (D : C.Domain (ordinal h).val)
    (p : Γ → Set (Continuum.Index ρ) → Prop)
    (f : (C.bind id).Code (fun z => p z.1 ((ordinal h).view z.2))) :
    C.Code (fun γ => ∃ s, IsClub s ∧ p γ s) :=
  (ordinal h).someSet (fun γ s => IsClub s ∧ p γ s)
    ((club h (D.up id) (C.last id)).code.and f)

end Codec
end Continuum.FiniteHeight
