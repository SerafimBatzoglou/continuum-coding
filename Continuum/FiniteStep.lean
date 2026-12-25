import Continuum.NamedFinite

/-! # The actual two-step order for Boolean labels and its quotient chain condition -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

variable {L : LabelsAt P V}

structure Combined (L : LabelsAt P V) where
  first : P
  part : FinitePart V

namespace Combined

instance : Preorder (Combined L) where
  le a b := a.first ≤ b.first ∧ (extension L a.part b.part).atCond a.first
  le_refl a := ⟨le_rfl,extension_refl _ _⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,extension_trans h.2 (Value.down _ h.1 k.2)⟩

instance [Nonempty P] : Nonempty (Combined L) := ⟨⟨Classical.choice ‹Nonempty P›,⊤⟩⟩

def prior (L : LabelsAt P V) : Projection (Combined L) P where
  proj := first
  mono _ _ h := h.1
  lift a q l := ⟨⟨q,a.part⟩,⟨l,extension_refl _ _⟩,le_rfl⟩

theorem compatible_min {a b : Combined L} (h : Compatible a.first b.first)
    (k : Compatible a.part b.part) : Compatible a b := by
  obtain ⟨p,x,y⟩ := h
  obtain ⟨r,m,n⟩ := k
  exact ⟨⟨p,r⟩,⟨x,extension_min m p⟩,y,extension_min n p⟩

theorem cc (L : LabelsAt P V) (kn : PairKnaster (ℵ_ 2) P) : ChainCondition (ℵ_ 2) (Combined L) := by
  have c : ChainCondition (ℵ_ 2) (FinitePart V) := fun f =>
    (Preparation.cc_of_knaster aleph0_lt_aleph_one.le Q.pairKnaster).many f
      (Size.aleph12.trans_eq (mk_ord_toType _).symm)
  intro f
  obtain ⟨i,j,d,a,b,e⟩ := kn.product_cc c (fun i => ((f i).first,(f i).part))
  exact ⟨i,j,d,compatible_min ⟨a.1,b.1,e.1⟩ ⟨a.2,b.2,e.2⟩⟩

theorem quotient (L : LabelsAt P V) (cl : ShortClosed ℵ₁ P) :
    (prior L).QuotientCC ℵ₁ := by
  have c : PreservesCC ℵ₁ P (FinitePart V) := PreservesCC.closed regular_mu cl
    (Preparation.cc_of_knaster aleph0_lt_aleph_one.le Q.pairKnaster)
  intro p X valid bad
  let Y (i : Mu) (y : FinitePart V) := ⨆ a : P, X i ⟨a,y⟩
  have anti : ∀ q ≤ p, ∀ i j, i ≠ j → ∀ x y, (Y i x).atCond q → (Y j y).atCond q →
      Incompatible x y := by
    rintro q l i j ne x y g h ⟨z,u,v⟩
    obtain ⟨r,k,a,m⟩ := (some_at ..).mp g q le_rfl
    obtain ⟨s,d,b,n⟩ := (some_at ..).mp h r k
    obtain ⟨t,e,f⟩ := valid r (k.trans l) i _ m s d
    obtain ⟨o,w,g⟩ := valid s (d.trans (k.trans l)) j _ n t e
    have os := w.trans e
    have or' := os.trans d
    apply bad o (or'.trans (k.trans l)) i j ne ⟨a,x⟩ ⟨b,y⟩
      (Value.down _ or' m) (Value.down _ os n) ⟨o,z⟩
      ⟨w.trans f,extension_min u o⟩ ⟨g,extension_min v o⟩
    exact le_cone.mp le_rfl
  obtain ⟨q,l,a,u⟩ := c p Y anti
  exact ⟨q,l,a,fun r k i x h => u r k i x.part (pick_at x.first h)⟩

end Combined

end Continuum.Iteration.Prescribe
end
