import SingularAdaptResult
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Release
open Continuum SmallName Internal Value Cardinal Ordinal Preparation SingularProduct
open Fol bSet
open Sentence (sigma)
open Wide.Param (Plateau)
variable {P : Type} [Preorder P] [Nonempty P]

def Scheme (P : Type) [Preorder P] [Nonempty P] :=
  ∀ j : Option ℕ, boolean_realize_sentence (_root_.V (Value P)) (Powers.equality j) = ⊤

theorem originalScheme (w : Sentence.Witness sigma P) : Scheme P := by
  obtain ⟨_,⟨_,_,_,pr⟩,_,pow,_,_⟩ := w
  have lev : FiniteLevels P := finite_uncollapsed (fun κ _ => pr.1 κ)
  intro j
  have rng : ℵ₀ ≤ Powers.target j ∧ Powers.target j ≤ K := by
    cases j with
    | none => exact ⟨aleph0_le_aleph _,le_rfl⟩
    | some n => exact ⟨aleph0_le_aleph _,aleph_le_aleph.mpr (natCast_lt_omega0 n).le⟩
  obtain ⟨x,y⟩ := pow _ rng.1 rng.2
  rw [Powers.equalityValue lev]
  exact (congrArg₂ (· ⊓ ·) x y).trans (inf_top_eq _)

theorem levelValue (h : Adapt.Heights P) {n : ℕ} (m : ℕ)
    (v : Translate.Env P n) (x : Fin n) :
    evalF v (Internal.level m x) = get v x =ᴮ ground P (Adapt.level m).ord := by
  induction m generalizing n with
  | zero =>
    rw [Internal.level]
    exact zero_value (get v x)
  | succ m ih =>
    rw [Internal.level]
    rw [Internal.select v (ground P (Adapt.level m).ord) _ _ (fun y => ih (DVec.cons y v) 0)]
    exact nextF_of (h.2.1 m) _ _ _ rfl

def adjustedTarget : Option ℕ → Cardinal.{0}
  | none => Adapt.top
  | some n => Adapt.level n

theorem coordinateValue (h : Adapt.Heights P) (j : Option ℕ) (x : Obj P) :
    evalF (Bound.three x (ground P (Order.succ Adapt.top).ord) (ground P Adapt.top.ord))
      (Powers.coordinate j) = x =ᴮ ground P (adjustedTarget j).ord := by
  cases j with
  | none => rfl
  | some n =>
    exact levelValue h n (Bound.three x (ground P (Order.succ Adapt.top).ord)
      (ground P Adapt.top.ord)) 0

theorem adjustedScheme (w : Adapt.Witness sigma P) : Scheme P := by
  obtain ⟨⟨_,_,_,pr,_,pow⟩,h,_,_⟩ := w
  intro j
  have rng : ℵ₀ ≤ adjustedTarget j ∧ adjustedTarget j ≤ Adapt.top := by
    cases j with
    | none => exact ⟨Adapt.infTop,le_rfl⟩
    | some n => exact ⟨Adapt.fits n,(Adapt.short n).le⟩
  obtain ⟨x,y⟩ := pow _ rng.1 rng.2
  let k := ground P Adapt.top.ord
  let b := ground P (Order.succ Adapt.top).ord
  let a := ground P (adjustedTarget j).ord
  have step (y : Obj P) :
      evalF (DVec.cons y (DVec.cons k DVec.nil)) (nextF 0 1) = y =ᴮ b :=
    nextF_of (successor_preserved Adapt.infTop pr) _ _ _ rfl
  unfold Powers.equality
  change evalF (P := P) DVec.nil _ = _
  rw [Internal.select _ k _ _ h.2.2.1]
  rw [Internal.select _ b _ _ step]
  rw [Internal.select _ a _ _ (coordinateValue h j)]
  rw [Internal.select _ (bv_powerset a) _ _ (fun _ => rfl)]
  unfold evalF
  rw [boolean_realize_bounded_formula_and]
  let v : Translate.Env P 4 := DVec.cons (bv_powerset a) (Bound.three a b k)
  exact (congrArg₂ (· ⊓ ·) ((injects_eq v 0 2).trans x)
    ((injects_eq v 2 0).trans y)).trans (inf_top_eq _)

end Singular.Signal.Release
end
