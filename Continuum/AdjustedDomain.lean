import Continuum.WidthCollection
import Continuum.FlexibleCut
import Continuum.HereditaryDomain

/-! # The full hereditary universe at every adjusted height -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}


open Language Fol FiniteHeight.Template.Boolean
variable [Nonempty P]

theorem adjusted_size (inf : ℵ₀ ≤ μ) (le : κ ≤ μ) (cap : CollectsAt μ P)
    (hits : ∀ I : Type, #I ≤ μ → Nonempty (Hits P κ I)) (x : Obj P) :
    SmallName.Internal.small x (ground P κ.ord) = x ∈ᴮ domain μ P := by
  apply le_antisymm _ (domain_after_collapse inf hits x)
  intro p m
  exact domain_at inf cap x ((SmallName.Internal.small_iff x μ p).mp (small_mono le p m))

theorem Iterated.domain_eq (it : Iterated n P) (l : j ≤ n) (x : Obj P) :
    SmallName.Internal.small x (ground P (height j).ord) = x ∈ᴮ domain (width j) P :=
  adjusted_size (infinite _) (height_le _) (it.collect j) (it.data.collapsed j l) x

theorem Iterated.overH_eq (it : Iterated n P) (l : j ≤ n)
    {U E : Type} [Fintype U] [Fintype E] (φ : PiTwo U E) :
    boolean_realize_sentence (_root_.V (Value P)) (overH j φ) =
      truth φ.relative (fun _ => domain (width j) P) :=
  overH_by (ground P (height j).ord) _ (fun y =>
    it.data.identify (l.trans (Nat.le_succ _)) (DVec.cons y DVec.nil) 0) (it.domain_eq l) φ

theorem Iterated.overH_iff (it : Iterated n P) (l : j ≤ n)
    {U E : Type} [Fintype U] [Fintype E] (φ : PiTwo U E) (p : P) :
    forcedAt p (overH j φ) ↔ forces (width j) p φ := by
  unfold forcedAt forced_in
  rw [it.overH_eq l,le_cone,domain_iff]

end Continuum.Preparation.Batch
end
