import Continuum.SuccessiveChoices

/-! # Bounding arbitrary antichain labels on a cone of a closed first forcing -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest
variable {θ ρ κ : Cardinal.{0}} {P R I X : Type} [Preorder P] [Preorder R]
    {π : Projection R P} {p : P} {W : X → P → Prop} {rel : X → X → Prop}

/-- The labels may lie in an arbitrarily large set. The bound is taken
after shrinking the first condition and applies to all its extensions. -/
theorem few_labels (reg : RegularHeight θ) (cl : ShortClosed θ P) (cc : π.QuotientCC θ)
    (key : X → I) (cond : X → R) (p : P) (W : X → P → Prop)
    (active : ∀ x q, W x q → q ≤ π.proj (cond x))
    (conflict : ∀ x y q r, q ≤ p → r ≤ p → W x q → W y r →
      ∀ z ≤ cond x, z ≤ cond y → ∀ t ≤ q, t ≤ r → t ≤ π.proj z → key x = key y) :
    ∃ q ≤ p, ∃ s : Set I, #s < θ ∧ ∀ r ≤ q, ∀ x, W x r → key x ∈ s := by
  by_contra! bad
  have ex : Extensible θ p W (fun x y => key x ≠ key y) := by
    intro q l s h
    obtain ⟨r,d,x,m,k⟩ := bad q l (key '' s) (mk_image_le.trans_lt h)
    exact ⟨r,d,x,m,fun y g e => k ⟨y,g,e⟩⟩
  obtain ⟨F,next⟩ := ex.series reg cl
  let Y (i : Index θ) (x : R) := close fun q =>
    ∃ a, q ≤ a.val ∧ cond ((F i).val a) = x
  obtain ⟨q,l,b,limit⟩ := cc p Y (by
    intro q _ i x m r k
    obtain ⟨t,d,a,n,rfl⟩ := m r k
    exact ⟨t,d,n.trans (active _ _ ((F i).ok a))⟩) (by
    intro q _ i j ne x y m n z zx zy c
    obtain ⟨r,d,a,ha,rfl⟩ := m q le_rfl
    obtain ⟨o,e,b,hb,rfl⟩ := n r d
    obtain ⟨t,g,u⟩ := c o (e.trans d)
    have ta := g.trans (e.trans ha)
    have tb := g.trans hb
    have eq := conflict _ _ _ _ ((F i).le a) ((F j).le b) ((F i).ok a) ((F j).ok b)
      z zx zy t ta tb u
    rcases lt_or_gt_of_ne ne with v|v
    · exact next i j v a b ⟨t,ta,tb⟩ eq
    · exact next j i v b a ⟨t,tb,ta⟩ eq.symm)
  obtain ⟨r,m,t,k,g⟩ := (F b).row.pred q l
  exact (lt_irrefl b) (limit t k b (cond ((F b).val ⟨r,m⟩))
    (fun s d => ⟨s,le_rfl,⟨r,m⟩,d.trans g,rfl⟩))

theorem widen_quotient (reg : RegularHeight θ) (high : RegularHeight ρ)
    (le : θ ≤ ρ) (cl : ShortClosed θ P) (cc : π.QuotientCC θ) : π.QuotientCC ρ := by
  intro p X act conflict
  let W (x : Index ρ × R) (q : P) := q ≤ π.proj x.2 ∧ (X x.1 x.2).atCond q
  obtain ⟨q,l,s,sm,h⟩ := few_labels reg cl cc Prod.fst Prod.snd p W
    (fun _ _ m => m.1) (by
      intro x y q r a _ m n z zx zy t tq tr tz
      by_contra ne
      exact conflict t (tq.trans a) _ _ ne _ _ (Value.down _ tq m.2) (Value.down _ tr n.2)
        z zx zy (fun r d => ⟨r,le_rfl,d.trans tz⟩))
  obtain ⟨b,g⟩ := high.strict_bound (sm.trans_le le) Subtype.val
  refine ⟨q,l,b,?_⟩
  intro r d i x m
  obtain ⟨u,e,k⟩ := act _ (d.trans l) i x m _ le_rfl
  exact g ⟨i,h _ (e.trans d) (i,x) ⟨k,Value.down _ e m⟩⟩

end Continuum.Preparation
end
