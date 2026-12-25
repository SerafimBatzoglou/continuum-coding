import Continuum.FiniteStep

/-! # Preserving the first uncountable cardinal through the two forcings -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

variable {L : LabelsAt P V}

open Preparation

theorem closed_quotient_preserves {ρ : Cardinal.{0}} (reg : RegularHeight ρ)
    [Preorder R] (π : Projection R P) (cl : ShortClosed ρ P) (cc : π.QuotientCC ρ) :
    Preserved R ρ := by
  intro α lt a g _ single onto
  let bound (i : α.ToType) (p : P) := ∃ k : Index ρ,
    ∀ x ≤ a, π.proj x ≤ p → ∀ j, (g i j).atCond x → j < k
  have many (i : α.ToType) (p : P) (_ : p ≤ π.proj a) : ∃ q ≤ p, bound i q := by
    let F (j : Index ρ) (x : R) :=
      cone (π.proj x) ⊓ Value.const P (x ≤ a ∧ (g i j).atCond x)
    obtain ⟨q,l,b,t⟩ := cc p F (fun _ _ _ _ h => h.1) (by
      intro r _ j k ne x y h e z u v _
      exact ne (single z (u.trans h.2.1) i j k
        (Value.down _ u h.2.2) (Value.down _ v e.2.2)))
    exact ⟨q,l,b,fun x m d j h => t _ d j x ⟨le_cone.mp le_rfl,m,h⟩⟩
  have sm : #α.ToType < ρ := (mk_toType _).trans_lt (lt_ord.mp lt)
  obtain ⟨p,l,t⟩ := Batch.together reg cl sm (π.proj a) bound many (by
    rintro i q r k ⟨b,e⟩
    exact ⟨b,fun x m d => e x m (d.trans k)⟩)
  choose b below using t
  obtain ⟨k,u⟩ := reg.strict_bound sm b
  obtain ⟨y,d,v⟩ := π.lift a p l
  obtain ⟨x,e,i,g⟩ := (some_at ..).mp (onto k) y d
  exact (u i).not_ge (below i x (e.trans d) ((π.mono e).trans v) k g).le

theorem Combined.uncollapsed [Nonempty P] (rules : Fact3) (L : LabelsAt P V)
    (cl : ShortClosed ℵ₁ P) (kn : PairKnaster (ℵ_ 2) P) : Uncollapsed (Combined L) := by
  intro κ k
  have le := succ_aleph0.ge.trans (Order.succ_le_iff.mpr k)
  rcases le.eq_or_lt with rfl | lt
  · exact closed_quotient_preserves regular_mu (prior L) cl (quotient L cl)
  · exact rules.chain _ regular_kappa _ (cc L kn) κ
      (succ_mu.ge.trans (Order.succ_le_iff.mpr lt))



/-- A condition may specify a new choice among all finite conditions. -/
structure Chosen (L : LabelsAt P V) where
  first : P
  name : FinitePart V → Value P
  total : (⨆ x, name x).atCond first
  single : ∀ p ≤ first, ∀ a b, (name a).atCond p → (name b).atCond p → a = b

namespace Chosen

instance : Preorder (Chosen L) where
  le a b := a.first ≤ b.first ∧ ∀ p ≤ a.first, ∀ x y,
    (a.name x).atCond p → (b.name y).atCond p → (extension L x y).atCond p
  le_refl a := ⟨le_rfl,fun p l x y m n => by
    rw [a.single p l x y m n]; exact extension_refl _ _⟩
  le_trans a b c u v := by
    refine ⟨u.1.trans v.1,fun p l x y m n => ?_⟩
    apply Value.regular
    intro q d
    obtain ⟨r,k,z,e⟩ := (some_at ..).mp b.total q (d.trans (l.trans u.1))
    have h := k.trans (d.trans l)
    exact ⟨r,k,extension_trans (u.2 _ h x z (Value.down _ (k.trans d) m) e)
      (v.2 _ (h.trans u.1) z y e (Value.down _ (k.trans d) n))⟩

def fixed (a : Combined L) : Chosen L where
  first := a.first
  name x := Value.const _ (x = a.part)
  total := pick_at a.part rfl
  single _ _ _ _ e f := Eq.trans e (Eq.symm f)

theorem fixed_le (a b : Combined L) : fixed a ≤ fixed b ↔ a ≤ b := by
  refine ⟨fun h => ⟨h.1,h.2 _ le_rfl _ _ rfl rfl⟩,fun h => ⟨h.1,?_⟩⟩
  intro r l x y e f
  rw [show x = a.part from e,show y = b.part from f]
  exact Value.down _ l h.2

theorem dense (a : Chosen L) : ∃ b, fixed b ≤ a := by
  obtain ⟨p,l,x,h⟩ := (some_at ..).mp a.total a.first le_rfl
  refine ⟨⟨p,x⟩,l,fun r k y z e f => ?_⟩
  rw [show y = x from e,a.single r (k.trans l) x z (Value.down _ k h) f]
  exact extension_refl _ _

end Chosen

end Continuum.Iteration.Prescribe
end
