import Continuum.PackedJoint

/-! # The iteration quotient over the closed preparation with unused factors -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}
open Iteration (Label Point NumberedName TreeInput firstLevel height BijectionAt)
open Stem
variable {G : Arithmetic (base 0) (base 1)} {N : Stem (base 1) → Value P}
    {π : Projection R P} {x y : Point} {s t : Stem (base 1)} {p : P}
open Iteration.Prescribe (LabelsAt FinitePart Combined extension_min extension_refl)
namespace Bottom
variable {I J V X : Type} {L : LabelsAt P V} {Z : J → Stem (base 1) → Value P}
    {pick : I × Bool ↪ J}
open Iteration (Raw Plan)
variable {t : TreesAt G Z}
variable [LinearOrder I] {D : Plan (trees t L X pick)}

def start (D : Plan (trees t L X pick)) := compose D.initial (head L X)

def avoids (a : Raw (trees t L X pick)) (u : Set J) :=
  ∀ i ∈ a.supp, place a i ∉ u

theorem pair {B : Type} {idx : B → Index (base 1)} {W : B → P → Prop}
    (cl : ShortClosed (base 1) P) (x : B → D.Cond) (many : Abundant idx W p)
    (down : ∀ a q r, r ≤ q → W a q → W a r)
    (le : ∀ a q, W a q → q ≤ (start D).proj (x a))
    (u : Set J) (size : #u < base 0) (F : B → u → Stem (base 1))
    (spare : ∀ a q, W a q → avoids (x a).val u ∧ ∀ i : u, (Z i.val (F a i)).atCond q) :
    ∃ z : D.Cond, ∃ a b, idx a ≠ idx b ∧ (start D).proj z ≤ p ∧
      W a ((start D).proj z) ∧ W b ((start D).proj z) ∧ z ≤ x a ∧ z ≤ x b ∧
      z.val.supp = (x a).val.supp ∪ (x b).val.supp ∧
      ∀ i : u, ∃ w, (Z i.val w).atCond ((start D).proj z) ∧ w ≤ F a i ∧ w ≤ F b i := by
  let H (a : B × Box L X I Z) (q : P) :=
    W a.1 q ∧ q ≤ a.2.first.1.1.first ∧ Packed a.2 (x a.1).val
  have abundant : Abundant (idx ∘ Prod.fst) H p := by
    intro q l j
    obtain ⟨r,d,a,m,e⟩ := many q l j
    obtain ⟨w,k,h⟩ := pack cl (x a).val r (le _ _ m)
    exact ⟨_,k.trans d,(a,w),⟨down _ _ _ k m,le_rfl,h⟩,e⟩
  obtain ⟨w,a,b,ne,k,ha,hb,wa,wb,v⟩ := PickOrder.pair t cl (traces L X I) Prod.snd abundant
    (fun _ _ _ l m => ⟨down _ _ _ l m.1,l.trans m.2.1,m.2.2⟩) (fun _ _ m => m.2.1)
    u size (fun a => F a.1) (by
      intro a q h i
      have s := spare _ _ h.1
      refine ⟨?_,s.2 i⟩
      rw [h.2.2.2.1]
      rintro ⟨j,m,e⟩
      exact s.1 _ m (e.symm ▸ i.property))
  obtain ⟨z,l,d,e,s⟩ := Packed.joint (D := D) ha.2.2 hb.2.2 wa wb
  have eq : (start D).proj z = w.first.1.1.first := congrArg (fun a => a.1.first) e
  refine ⟨z,a.1,b.1,ne,?_⟩
  rw [eq]
  exact ⟨k,ha.1,hb.1,l,d,s,v⟩

theorem quotient (cl : ShortClosed (base 1) P) (D : Plan (trees t L X pick)) :
    (start D).QuotientCC (base 1) := by
  intro p Y act bad
  by_contra! no
  let W (a : Index (base 1) × D.Cond) (q : P) :=
    q ≤ (start D).proj a.2 ∧ (Y a.1 a.2).atCond q
  have many : Abundant Prod.fst W p := by
    intro q l b
    obtain ⟨r,k,i,x,g,m⟩ := no q l b
    obtain ⟨s,d,u⟩ := act r (k.trans l) i x g _ le_rfl
    exact ⟨s,d.trans k,(i,x),⟨u,Value.down _ d g⟩,m⟩
  obtain ⟨z,a,b,ne,l,ha,hb,za,zb,_⟩ := pair (D := D) cl Prod.snd many
    (fun _ _ _ l m => ⟨l.trans m.1,Value.down _ l m.2⟩) (fun _ _ m => m.1)
    ∅ (by rw [FiniteHeight.base0]; exact lt_aleph0_iff_set_finite.mpr finite_empty)
    (fun _ i => False.elim i.property) (fun _ _ _ => ⟨fun _ _ h => h,fun i => False.elim i.property⟩)
  exact bad _ l _ _ ne _ _ ha.2 hb.2 z za zb (le_cone.mp le_rfl)

end Bottom
end Continuum.Preparation
end
