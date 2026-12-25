import Continuum.LowerSelection

/-! # A new cofinal path has opposite bit decisions over compatible projections -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {R : Type} [Preorder R] {τ : Cardinal.{0}} {G : Ranked R P ρ}
    {a c d : R} {u : Set I}

variable {π : Projection R P} {μ β : Cardinal.{0}} {B : Levels P β μ}
  {X : Path R μ} {u v : Index β} {o t h₀ : Index μ}

def SplitAt (π : Projection R P) (X : Path R μ) (a : R) (t : Index μ) :=
  ∃ d ≤ a, ∃ e ≤ a, Compatible (π.proj d) (π.proj e) ∧
    (X t).atCond d ∧ (X t)ᶜ.atCond e

theorem CofinalPath.reflect (m : CofinalPath (moveTree π B) a X)
    (one : ∀ t, ¬ SplitAt π X a t) : ∃ y, CofinalPath B (π.proj a) y := by
  let y (i) := Value.close fun p => ∃ c ≤ a, p ≤ π.proj c ∧ (X i).atCond c
  have eq (i) : Same a (X i) (pull π (y i)) := by
    intro c d
    constructor
    · exact fun g _ l => ⟨_,le_rfl,c,d,l,g⟩
    intro g
    apply Value.regular
    intro r k
    obtain ⟨t,h,m|m⟩ := (X i).casesAt r
    · exact ⟨t,h,m⟩
    obtain ⟨p,l,z,v,e,b⟩ := g (π.proj t) (π.mono (h.trans k))
    exact False.elim (one i ⟨z,v,t,h.trans (k.trans d),⟨p,e,l⟩,b,m⟩)
  exact ⟨y,fun i => through_iff.mp ((m i).change (fun j _ => eq j))⟩

def Opposite (B : Levels P β μ) (π : Projection R P) (X : Path R μ)
    (a : R) (i : Index μ × Index μ) (p : P) :=
  i.1 ≤ i.2 ∧ ∃ b d e, d ≤ a ∧ e ≤ a ∧ p ≤ π.proj d ∧ p ≤ π.proj e ∧
    Agree d i.1 X (project π (B i.1 b)) ∧ Agree e i.1 X (project π (B i.1 b)) ∧
    (X i.2).atCond d ∧ (X i.2)ᶜ.atCond e

theorem CofinalPath.opposite (m : CofinalPath (moveTree π B) a X)
    (no : ∀ p ≤ π.proj a, ∀ y, ¬ CofinalPath B p y)
    (l : p ≤ π.proj a) (i : Index μ) :
    ∃ q ≤ p, ∃ j, Opposite B π X a (i,j) q := by
  obtain ⟨r,d,k⟩ := π.lift _ _ l
  obtain ⟨c,f,b,g⟩ := m i r d
  have ca := f.trans d
  have path : CofinalPath (moveTree π B) c X := fun t => (m t).down ca
  have ex : ∃ j, SplitAt π X c j := by
    by_contra! one
    obtain ⟨y,v⟩ := path.reflect one
    exact no _ (π.mono ca) y v
  obtain ⟨j,u,y,v,z,⟨q,s,t⟩,w,n⟩ := ex
  have le : i ≤ j := by
    by_contra! lt
    have h := (g j lt u y).mp w
    obtain ⟨x,e,b'⟩ := π.lift v q t
    exact n x e ((g j lt x (e.trans z)).mpr
      (Value.down (B i b j) (b'.trans s) h))
  exact ⟨q,s.trans ((π.mono (y.trans f)).trans k),j,le,b,u,v,
    y.trans ca,z.trans ca,s,t,g.down y,g.down z,w,n⟩

end Continuum.Preparation.Batch.Grove
end
