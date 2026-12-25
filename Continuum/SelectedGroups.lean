import Continuum.GroupRows

/-! # Simultaneous free groups and color decisions below one prepared condition -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {P R V I J X Y : Type} [Preorder P] [Preorder R]
    {s : I → Set V} {idx : I → Kappa} {a : I → P} {root : Set V} {p : P}

open Function

open Iteration.Prescribe (Raw)


open Iteration.Prescribe SmallName BooleanTest Test
open Iteration.Prescribe.Whole

namespace Colors
variable {r : Set (Sites V X Y)} {u : I → Raw V X Y}

variable {S : Type} {y : I → Set S} {o : Set S}

open Tags Presentation
variable {L : Type} [Countable L] {j : Mu}

variable {π : Projection P ArrayOrder}

structure ArrayFactor (π : Projection P ArrayOrder) (R : Type) [Preorder R] where
  prior : Projection P R
  closed : ShortClosed ℵ₁ R
  fac : Factors (ℵ_ 2) R
  join : ∀ q : R, ∀ b : ArrayOrder, ∃ t : P, π.proj t ≤ b ∧
    ∀ w, q ≤ prior.proj w → b ≤ π.proj w → t ≤ w

theorem split_groups (h : Plenty y idx a o p)
    (A : Arithmetic ℵ₁ (ℵ_ 2)) (B : ArrayFactor π R)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (sm : ∀ i, #(y i) < ℵ₁) (u : I → Raw Addresses X Y)
    {v : I → L → Addresses} (inj : ∀ i, Injective (v i))
    (sep : ∀ i k, y i ∩ y k ⊆ o → ∀ l m, v i l ≠ v k m)
    {tag : L → Mu} (miss : ∀ l, j ≠ tag l) :
    ∃ (g : Slots j → I) (t : P), Injective (idx ∘ g) ∧ Apart y o g ∧
      (∀ i, t ≤ a (g i)) ∧ (∃ base, Whole.uniform (u ∘ g) base) ∧
      ∀ z, (π.proj t).Matches (uncurry z) →
      ∀ i i₁ i₂, Presentation.K (rep j) i i₁ i₂ → ∀ n m k l,
        Free (G (tag l)) z (v (g (i,n)) l) (v (g (i₁,m)) l) (v (g (i₂,k)) l) := by
  choose δ b le fill using fun i => pad (π.proj (a i)) (v i)
  obtain ⟨q,d,K,f,ν,h₁,e⟩ := (h.project B.prior).chooseKey A B.fac δ (mk_ord_toType _).le
  have filled (i) : Padded (b (f i)) (v (f i)) ν := (e i).1 ▸ fill _
  let key i (x : L × Iio ν) := (b (f i)).val (v (f i) x.1,x.2.val)
  let _ : Countable (Iio ν) := mu_initial ν
  obtain ⟨s,z,N,m,x,h₂,eq⟩ := h₁.chooseKey A B.fac key (mu_functions ch _)
  let e' := m.trans f
  let _ : Nonempty (Slots j) := ⟨Hub.c,0⟩
  obtain ⟨r,k,g,ig,apart,below,w,pair⟩ := choose (J := Slots j) h₂ A B.fac ch B.closed
    (fun _ => sm _) (u ∘ e') (b ∘ e')
  let F := e' ∘ g
  have free : Apart y o F := apart
  obtain ⟨c,cb,yes⟩ := groups (v := v ∘ F) (b := b ∘ F)
    (fun _ => inj _) (fun i k n => sep _ _ (free i k n)) pair
    (fun _ => filled _) (fun i k l δ lt =>
      congrFun ((eq (g i)).1.trans (eq (g k)).1.symm) (l,⟨δ,lt⟩)) miss
  obtain ⟨t,tc,join⟩ := B.join r c
  exact ⟨F,t,ig,free,fun i => join _ (below i) ((cb i).trans (le _)),w,
    fun z h => yes z (h.weaken tc)⟩

end Colors
end Continuum.Preparation
end
