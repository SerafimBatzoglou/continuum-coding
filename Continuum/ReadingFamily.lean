import Continuum.FrozenPrefixes

/-! # Choosing one level while retaining densely many real descriptions -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {P R V I J X Y : Type} [Preorder P] [Preorder R]
    {s : I → Set V} {idx : I → Kappa} {a : I → P} {root : Set V} {p : P}

open Function

open Iteration.Prescribe (Raw)
variable {K : Type}

open Iteration.Prescribe SmallName BooleanTest Test
open Iteration.Prescribe.Whole

open FiniteHeight.Tower.Eval
variable {D : Type} {C : Cells 1 P} {π : Projection P ArrayOrder}

variable {L : LabelsAt P V} {ρ : Projection R P} {E : EventualMaps (Whole L X Y) R}

abbrev FixedHead (ρ : Projection R P) (E : EventualMaps (Whole L X Y) R) :=
  ∀ γ a, E.read γ (pull (Whole.head L X Y) (cone a)) = pull ρ (cone a)

theorem level_recipes (cl : ShortClosed ℵ₁ P) (cc : ρ.QuotientCC ℵ₁)
    (A : Arithmetic ℵ₁ (ℵ_ 2)) (fac : Factors (ℵ_ 2) P)
    (fix : FixedHead ρ E) (x : Kappa → Real R) (p : P) :
    ∃ q ≤ p, ∃ γ : Mu, ∃ (I : Type) (idx : I → Kappa) (a : I → P)
      (n : I → Recipe (Raw V X Y)) (r : Set (Sites V X Y)),
      Plenty (sites ∘ n) idx a r q ∧ ∀ i, a i ≤ p ∧ (n i).Countable ∧
        EqualReal ρ (a i) (x (idx i)) (Map.real (E.read γ) (readsRaw L (n i))) := by
  let S := {t : Kappa × P × Mu // t.2.1 ≤ p ∧ ∀ δ ≥ t.2.2, ∃ y,
    EqualReal ρ t.2.1 (x t.1) (Map.real (E.read δ) y)}
  let pos := fun t : S => t.val.1
  let atP := fun t : S => t.val.2.1
  have many : Plenty (fun _ : S => (∅ : Set Unit)) pos atP ∅ p := by
    intro q l b _ _
    obtain ⟨s,k,γ,h⟩ := relative_reading cl cc E (x b) q
    exact ⟨s,k,⟨(b,s,γ),k.trans l,h⟩,le_rfl,le_rfl,Subset.rfl,inter_subset_left⟩
  obtain ⟨q,l,J,g,γ,z,h⟩ := many.chooseKey A fac (fun t => t.val.2.2) (mk_ord_toType _).le
  let D (j : J) (s : P) (u : Recipe (Raw V X Y)) := u.Countable ∧
    EqualReal ρ s (x (pos (g j))) (Map.real (E.read γ) (readsRaw L u))
  have dense (j : J) (s) (k : s ≤ atP (g j)) : ∃ t ≤ s, ∃ u, D j t u := by
    obtain ⟨y,w⟩ := (g j).property.2 γ (h j).1.le
    obtain ⟨t,d,u,sm,f,b⟩ := local_nice cl (Whole.quotient L cl) y s
    refine ⟨t,d,Recipe.move Whole.flat u,sm.image _,?_⟩
    intro m n o v
    have e := (b.equal m n).lift (fix γ)
    have a := (readLocal f m n).lift (fix γ)
    exact (w m n o (v.trans (d.trans k))).trans ((e _ v).trans (a _ v))
  obtain ⟨K,c,b,v,w,hv⟩ := z.extend D dense
  let ν := pos ∘ g ∘ c
  have ab : Abundant ν (fun i o => o ≤ b i) q := by
    intro o e a
    obtain ⟨t,d,i,m,y,_⟩ := w o e a ∅ (by simp)
    exact ⟨t,d,i,m,y⟩
  have sm (i) : #(sites (v i)) < ℵ₁ := lt_aleph_one_iff.mpr
    (mk_le_aleph0_iff.mpr (sites_count (hv i).2.1).to_subtype)
  obtain ⟨t,d,r,_,room⟩ := ab.find_root A fac (fun _ _ _ e l => e.trans l) (s := sites ∘ v) sm
  exact ⟨t,d.trans l,γ,K,ν,b,v,r,room,fun i =>
    ⟨(hv i).1.trans (g (c i)).property.1,(hv i).2⟩⟩

end Continuum.Preparation
end
