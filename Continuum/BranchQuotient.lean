import Continuum.EntryReadings

/-! # The branch quotient chain condition and protected product entries -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {L : I → Levels P θ ρ} {C : I → Value P} {b : I} {τ : Cardinal.{0}}

namespace Sprout
variable {a c d : Sprout L C} {U : Set (Sprout L C)}

variable {X : Type} {idx : X → Index ρ} {W : X → P → Prop} {u : Set I}

theorem quotient (s : Pools P θ τ ρ) (g : ∀ b, Tree (L b)) (cc : ProductCC L) :
    (prior L C).QuotientCC ρ := by
  intro p X act conflict
  by_contra! bad
  let W (x : Index ρ × Sprout L C) q := q ≤ x.2.first ∧ (X x.1 x.2).atCond q
  have many : Abundant Prod.fst W p := by
    intro q l b
    obtain ⟨r,k,i,x,h,m⟩ := bad q l b
    obtain ⟨z,d,v⟩ := act r (k.trans l) i x h _ le_rfl
    exact ⟨z,d.trans k,(i,x),⟨v,Value.down _ d h⟩,m⟩
  obtain ⟨z,x,y,t,d,e,f,zx,zy,_⟩ := pair s g cc Prod.snd many
    (fun _ _ _ l v => ⟨l.trans v.1,Value.down _ l v.2⟩) (fun _ _ h => h.1)
    ∅ (by simpa using (aleph0_pos.trans_le s.reg.aleph0_le))
    (fun _ i => False.elim i.property) (fun _ i => False.elim i.property)
    (fun _ _ _ i => False.elim i.property)
  exact conflict _ d _ _ t.ne _ _ e.2 f.2 z zx zy (le_cone.mp le_rfl)

def protect (x : Sprout L C) (b : I) (N : Node θ ρ → Value P) (v : Node θ ρ) : Value P := by
  classical
  exact if b ∈ x.support then (C b ⊓ x.entry b v) ⊔ ((C b)ᶜ ⊓ N v) else N v

variable {N : Node θ ρ → Value P} {v : Node θ ρ}

theorem protect_active (m : b ∈ a.support) (h : (C b).atCond p)
    (t : (protect a b N v).atCond p) : (a.entry b v).atCond p := by
  simp only [protect,ite_eq_left m] at t
  apply Value.regular
  intro q l
  obtain ⟨r,d,e|e⟩ := t q l
  · exact ⟨r,d,e.2⟩
  exact False.elim (e.1 r le_rfl (Value.down _ (d.trans l) h))

theorem protect_spare (h : (C b)ᶜ.atCond p)
    (t : (protect a b N v).atCond p) : (N v).atCond p := by
  by_cases m : b ∈ a.support
  · simp only [protect,ite_eq_left m] at t
    apply Value.regular
    intro q l
    obtain ⟨r,d,e|e⟩ := t q l
    · exact False.elim (h r (d.trans l) e.1)
    exact ⟨r,d,e.2⟩
  simpa only [protect,ite_eq_right m] using t

theorem protect_total (l : p ≤ a.first) (t : (⨆ v, N v).atCond p) :
    (⨆ v, protect a b N v).atCond p := by
  by_cases m : b ∈ a.support
  · simp only [protect,ite_eq_left m]
    apply (some_at ..).mpr
    intro q d
    obtain ⟨r,k,e|e⟩ := (C b).casesAt q
    · obtain ⟨z,w,v,h⟩ := (some_at ..).mp (entry_total m) r ((k.trans d).trans l)
      exact ⟨z,w.trans k,v,left_at ⟨Value.down _ w e,h⟩⟩
    obtain ⟨z,w,v,h⟩ := (some_at ..).mp t r (k.trans d)
    exact ⟨z,w.trans k,v,right_at ⟨Value.down _ w e,h⟩⟩
  simpa only [protect,ite_eq_right m] using t

end Sprout
end Continuum.Preparation.Batch.Grove
end
