import Continuum.LocalBound

/-! # A single numbered label system across every compatible completion -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}
variable {L : LabelsAt P V}

theorem commonRows (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (size : #V ≤ ℵ_ 2)
    (big : ℵ₁ < #I) (p : I → A (V × Mu)) :
    ∃ (J : Type) (e : J ↪ I) (z : V → Mu → Mu), ℵ₁ < #J ∧
      Function.Injective z ∧ ∀ i, (p (e i)).Matches (Function.uncurry z) := by
  classical
  choose d hd using fun i => (p i).bounded
  obtain ⟨J,f,δ,bj,eq⟩ := Levels.thin big d
  obtain ⟨t,bt,link⟩ := A.knaster ch (p ∘ f) bj
  let e := (Function.Embedding.subtype (fun j => j ∈ t)).trans f
  let u (x : V × Mu) := if h : ∃ i, x ∈ (p (e i)).dom then
    (p (e h.choose)).val x else Labels.zero
  obtain ⟨z,inj,read⟩ := completePrefix size u
    (show (Iio δ).Countable from countable_coe_iff.mp (mu_initial δ))
  refine ⟨t,e,z,bt,inj,?_⟩
  rintro i ⟨v,k⟩ h
  have lt : k < δ := (hd _ _ h).trans_eq (eq i)
  have ex : ∃ i, (v,k) ∈ (p (e i)).dom := ⟨i,h⟩
  change z v k = _
  rw [read v k lt]
  unfold u
  rw [dite_eq_left ex]
  exact A.agree (link _ ex.choose.property _ i.property) _ ex.choose_spec h

variable {c : Chart I V} {t : V → Mu} {δ : Mu}

def AgreesAt (c : Chart I V) (δ : Mu) (z w : V → Mu → Mu) (a : Fin 3 ↪ I) :=
  ∀ i, Agrees (range (c.single (a i))) δ z w

theorem numbered_over (h : c.Aligned t z δ) {a : Fin 3 ↪ I}
    (m : AgreesAt c δ z w a) (good : c.Good t w a) :
    Labels.Numbered c.pos t w δ (c.triple a) := by
  have aligned : (c.sub a).Aligned t w δ := by
    have k := h.sub a
    refine ⟨k.tags,?_,?_⟩
    · intro i j x ν lt
      erw [c.single_sub,c.single_sub]
      rw [← m i _ (mem_range_self x) ν lt.le,← m j _ (mem_range_self x) ν lt.le]
      exact h.common _ _ _ _ lt
    · intro i x y ne
      obtain ⟨ν,lt,d⟩ := h.diff (a i) x y ne
      refine ⟨ν,lt,?_⟩
      erw [c.single_sub,c.single_sub]
      rw [← m i _ (mem_range_self x) ν lt.le,← m i _ (mem_range_self y) ν lt.le]
      exact d
  have g := aligned.numbered (a := Function.Embedding.refl _) good
  have e : (c.sub a).triple (Function.Embedding.refl _) = c.triple a := by
    ext x
    cases x <;> rfl
  rw [e] at g
  exact g



theorem freeze_labels (h : c.Aligned t z δ) (size : #V ≤ ℵ_ 2) :
    ∃ l : Set c.Triple → RealCode, ∀ (a : Fin 3 ↪ I) (p : A (V × Mu)),
      (∀ w, p.Matches (Function.uncurry w) → AgreesAt c δ z w a ∧ c.Good t w a) →
      Whole.Frozen (splitLabels t) p l (c.triple a) := by
  by_cases ex : ∃ (a : Fin 3 ↪ I) (w : V → Mu → Mu), Function.Injective w ∧
      AgreesAt c δ z w a ∧ c.Good t w a
  · obtain ⟨b,w,iw,m,good⟩ := ex
    let l (s : Set c.Triple) := Labels.label t w (c.triple b '' s)
    refine ⟨l,?_⟩
    intro a p fits q le s hs
    have same (v : V → Mu → Mu) (inj : Function.Injective v)
        (ok : p.Matches (Function.uncurry v)) : l s = Labels.label t v (c.triple a '' s) := by
      obtain ⟨ag,g⟩ := fits _ ok
      apply (numbered_over h m good).preserve (numbered_over h ag g) iw inj _ _ hs
      · intro x
        exact (h.same_tag b (b 0) x).trans (h.same_tag a (b 0) x).symm
      · intro x ν lt
        obtain ⟨i,eq⟩ := c.represent b x
        obtain ⟨j,r⟩ := c.represent a x
        rw [eq,r,← m i _ (mem_range_self _) _ lt.le,← ag j _ (mem_range_self _) _ lt.le]
        exact h.common _ _ _ _ lt
    ext n
    constructor
    · intro g
      apply seen
      intro v inj ok
      rwa [← same v inj (ok.weaken le)]
    · intro nval
      obtain ⟨r,k,g⟩ := nval q le_rfl
      obtain ⟨v,inj,d⟩ := completeRows size r
      rw [same _ inj (d.weaken (k.trans le))]
      exact g v inj d
  · refine ⟨fun _ => ∅,fun a p fits => ?_⟩
    obtain ⟨w,inj,m⟩ := completeRows size p
    exact (ex ⟨a,w,inj,fits w m⟩).elim

end Continuum.Iteration.Prescribe
end
