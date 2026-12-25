import Continuum.PathSuccessor

/-! # Choosing a coherent sequence of labels for a path on a cone -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

/-- Simultaneous choices are names. There need be no stronger condition
on which all the labels become ground objects at once. -/
theorem select {F : I → J → P → Prop}
    (many : ∀ i q, q ≤ p → ∃ r ≤ q, ∃ j, F i j r)
    (down : ∀ i j q r, r ≤ q → F i j q → F i j r) :
    ∃ G : I → J → Value P, FunctionAt G p ∧
      ∀ i j q, (G i j).atCond q → ∀ r ≤ q, ∃ s ≤ r, F i j s := by
  let S (i) := {q | ∃ j, F i j q}
  choose A sub anti pred using fun i => antichain (S i)
  choose f g using fun i (a : A i) => sub i a.property
  let G (i j) := Value.close (fun q => ∃ a : A i, q ≤ a.val ∧ f i a = j)
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · intro i
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,d,t⟩ := many i q l
    obtain ⟨a,m,s,u,v⟩ := pred i r t
    let b : A i := ⟨a,m⟩
    exact ⟨s,u.trans d,f i b,fun z k => ⟨z,le_rfl,b,k.trans v,rfl⟩⟩
  · intro q _ i j k w t
    obtain ⟨r,l,a,u,rfl⟩ := w q le_rfl
    obtain ⟨s,d,b,v,rfl⟩ := t r l
    have e : a = b := Subtype.ext (by
      by_contra ne
      exact anti i a.property b.property ne ⟨s,d.trans u,v⟩)
    rw [e]
  intro i j q m r d
  obtain ⟨s,l,a,v,rfl⟩ := m r d
  exact ⟨s,l,down i _ _ _ v (g i a)⟩

theorem choose_labels {t : I → Index ρ} {B : I → Level P θ ρ}
    (v : ∀ a, Through p (t a) (B a) x) :
    ∃ G : I → Index θ → Value P, FunctionAt G p ∧
      ∀ a b q, (G a b).atCond q → Agree q (t a) x (B a b) := by
  obtain ⟨G,g,f⟩ := select (F := fun a b r => Agree r (t a) x (B a b))
    v (fun _ _ _ _ k m => m.down k)
  exact ⟨G,g,fun a b q m => Agree.dense (f a b q m)⟩

def traceBit (G : J → Value P) (f : J → Value P) := ⨆ j, G j ⊓ f j

theorem trace_at {G : I → J → Value P} (fn : FunctionAt G p)
    (f : J → Value P) {a : I} {b : J} (l : q ≤ p) (m : (G a b).atCond q) :
    (traceBit (G a) f).atCond q ↔ (f b).atCond q := by
  constructor
  · intro t
    apply Value.regular
    intro r d
    obtain ⟨s,e,c,w,u⟩ := (some_at ..).mp t r d
    obtain rfl := fn.single s ((e.trans d).trans l) a b c (Value.down _ (e.trans d) m) w
    exact ⟨s,e,u⟩
  exact fun u => pick_at b ⟨m,u⟩

end Continuum.Preparation.Batch.Grove
end
