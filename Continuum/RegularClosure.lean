import Continuum.LocalBounds

/-! # Simultaneous closure points from regularity of the height -/

noncomputable section
namespace Continuum.StationaryName.RegularIn
open Cardinal Set

variable {κ : Cardinal.{0}} {P I : Type} [Preorder P]

/-- A least strict bound over all subcones gives a decision of the
local supremum. Two such decisions on compatible cones agree. -/
def Least (G : Index κ → P → Prop) (a : Index κ) (p : P) :=
  G a p ∧ ∀ b < a, ∀ q ≤ p, ¬ G b q

theorem minimize (G : Index κ → P → Prop) (p : P)
    (ex : ∃ q ≤ p, ∃ a, G a q) : ∃ q ≤ p, ∃ a, Least G a q := by
  obtain ⟨q,l,b,g⟩ := ex
  obtain ⟨a,⟨r,k,m⟩,n⟩ := wellFounded_lt.has_min {a | ∃ t ≤ p, G a t} ⟨b,q,l,g⟩
  exact ⟨r,k,a,m,fun z h t d f => n z ⟨t,d.trans k,f⟩ h⟩

theorem closure (reg : RegularHeight κ) (h : RegularIn κ P) : ClosurePoints κ P := by
  intro I lt F one p o
  let _ := reg.no_max
  let G (x y : Index κ) (q : P) :=
    x < y ∧ ∀ i a, a < x → ∀ b r, Compatible q r → F i a b r → b < y
  have mono (x y) {s q : P} (l : s ≤ q) (g : G x y q) : G x y s :=
    ⟨g.1,fun i a u b r ⟨t,d,k⟩ => g.2 i a u b r ⟨t,d.trans l,k⟩⟩
  have step (x : Index κ) (q : P) : ∃ s ≤ q, ∃ y, Least (G x) y s := by
    apply minimize
    have small : #(I × Iio x) < κ := by
      simp only [mk_prod,Cardinal.lift_id]
      exact mul_lt_of_lt reg.unct.le lt (Index.small x)
    obtain ⟨s,d,y,b⟩ := h.bound o small (fun i => F i.1 i.2.val)
      (fun i => one i.1 i.2.val) q
    obtain ⟨z,k⟩ := exists_gt x
    exact ⟨s,d,max y z,k.trans_le (le_max_right _ _),
      fun i a u v r c m => (b (i,⟨a,u⟩) v r c m).trans_le (le_max_left _ _)⟩
  let R : ℕ → Index κ → P → Prop :=
    Nat.rec (motive := fun _ => Index κ → P → Prop) (fun x _ => x = o)
      (fun _ prev y q => ∃ x, prev x q ∧ Least (G x) y q)
  have stable (n y) {s q : P} (l : s ≤ q) (m : R n y q) : R n y s := by
    induction n generalizing y with
    | zero => exact m
    | succ n ih =>
      obtain ⟨x,a,b,c⟩ := m
      exact ⟨x,ih x a,mono x y l b,fun z u t k => c z u t (k.trans l)⟩
  have single (n x y q r) (a : R n x q) (b : R n y r) (c : Compatible q r) : x = y := by
    induction n generalizing x y with
    | zero => exact (show x = o from a).trans (show y = o from b).symm
    | succ n ih =>
      obtain ⟨u,m,g,k⟩ := a
      obtain ⟨v,d,f,l⟩ := b
      obtain rfl := ih u v m d
      obtain ⟨t,s,z⟩ := c
      exact le_antisymm (not_lt.mp (fun lt => k _ lt t s (mono _ _ z f)))
        (not_lt.mp (fun lt => l _ lt t z (mono _ _ s g)))
  let U (a : Index κ) (q : P) := ∀ n x r, Compatible q r → R n x r → x < a
  have sm : #ℕ < κ := mk_nat.trans_lt reg.unct
  obtain ⟨q,k,a,u,least⟩ := minimize U p (h.bound o sm R single p)
  refine ⟨q,k,a,u 0 o q ⟨q,le_rfl,le_rfl⟩ rfl,?_⟩
  intro i b ba y r l m
  have ex : ∃ n x t, Compatible r t ∧ R n x t ∧ b ≤ x := by
    by_contra! no
    exact least b ba r l no
  obtain ⟨n,x,t,⟨s,d,e⟩,v,z⟩ := ex
  obtain ⟨w,f,j,g⟩ := step x s
  have hj : R (n+1) j w := ⟨x,stable n _ (f.trans e) v,g⟩
  obtain ⟨w',f',j',g'⟩ := step j w
  have hj' : R (n+2) j' w' := ⟨j,stable (n+1) j f' hj,g'⟩
  have wr := f'.trans (f.trans d)
  exact (g'.1.2 i b (z.trans_lt g.1.1) y r ⟨w',le_rfl,wr⟩ m).trans
    (u (n+2) j' w' ⟨w',wr.trans l,le_rfl⟩ hj')

end Continuum.StationaryName.RegularIn
end
