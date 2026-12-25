import Continuum.PackedChain

/-! # Preserving every unused finite product on every prefix cone -/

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

variable {S : Type} [Preorder S]

def IndependentAt (π : Projection S P) (Z : J → Stem (base 1) → Value P)
    (u : Set J) (p : S) :=
  ∀ F : Index (base 1) → (u → Stem (base 1)) → S → Prop,
    (∀ j q, q ≤ p → ∃ r ≤ q, ∃ f, F j f r) →
    (∀ j f r, F j f r → ∀ i : u, (Z i.val (f i)).atCond (π.proj r)) →
    ∃ j k, j ≠ k ∧ ∃ x y f g, F j f x ∧ F k g y ∧ Compatible x y ∧ Compatible f g

theorem unused (cl : ShortClosed (base 1) P) (π : Projection S P)
    (embed : S → D.Cond) (eq : ∀ a, π.proj a = (start D).proj (embed a))
    (joint : ∀ a b, ∀ z ≤ embed a, z ≤ embed b →
      z.val.supp = (embed a).val.supp ∪ (embed b).val.supp → Compatible a b)
    (u : Set J) (sm : u.Finite) (p : S) (no : ∀ q ≤ p, avoids (embed q).val u) :
    IndependentAt π Z u p := by
  intro F dense valid
  let B := Index (base 1) × S × (u → Stem (base 1))
  let W (a : B) (q : P) := q ≤ π.proj a.2.1 ∧ a.2.1 ≤ p ∧ F a.1 a.2.2 a.2.1
  have many : Abundant Prod.fst W (π.proj p) := by
    intro q l j
    obtain ⟨r,d,e⟩ := π.lift p q l
    obtain ⟨s,k,f,m⟩ := dense j r d
    exact ⟨π.proj s,(π.mono k).trans e,(j,s,f),⟨le_rfl,k.trans d,m⟩,le_rfl⟩
  obtain ⟨z,a,b,n,_,ha,hb,za,zb,s,h⟩ := pair cl (fun a => embed a.2.1) many
    (fun _ _ _ k m => ⟨k.trans m.1,m.2⟩) (fun _ _ m => m.1.trans_eq (eq _))
    u (by rw [FiniteHeight.base0]; exact lt_aleph0_iff_set_finite.mpr sm)
    (fun a => a.2.2) (fun _ _ m => ⟨no _ m.2.1,fun i =>
      Value.down _ m.1 (valid _ _ _ m.2.2 i)⟩)
  choose f _ l k using h
  exact ⟨_,_,n,_,_,_,_,ha.2.2,hb.2.2,joint _ _ z za zb s,f,l,k⟩

theorem unused_prefix (cl : ShortClosed (base 1) P) (D : Plan (trees t L X pick))
    {A : Set I} (init : IsLowerSet A) (u : Set J) (sm : u.Finite) (p : D.Prefix A)
    (no : ∀ q ≤ p, avoids q.val u) :
    IndependentAt (compose (D.baseMap A) (head L X)) Z u p := by
  refine unused cl _ (D.includeStage A) (fun _ => rfl) ?_ _ sm p no
  exact fun a b z za zb _ => ⟨(D.restrictTo init).proj z,
    Raw.restrict_le za a.property.2,Raw.restrict_le zb b.property.2⟩

theorem spare (cl : ShortClosed (base 1) P) {p : D.Cond} (j : J)
    (no : ∀ q ≤ p, avoids q.val {j}) :
    StemCC (pullTrees (start D) Z j) p := by
  have h := unused (D := D) cl (start D) id (fun _ => rfl)
    (fun _ _ z l k _ => ⟨z,l,k⟩) {j} (finite_singleton _) p no
  intro F dense valid
  let v : ({j} : Set J) := ⟨j,rfl⟩
  obtain ⟨i,k,n,x,y,f,g,a,b,c,z,l,r⟩ := h (fun i u q => F i (u v) q) (by
    intro i q l
    obtain ⟨r,d,w,m⟩ := dense i q l
    exact ⟨r,d,fun _ => w,m⟩) (by
    rintro i u q m ⟨w,e⟩
    obtain rfl : w = j := e
    exact valid _ _ _ m)
  exact ⟨i,k,n,x,y,_,_,a,b,c,_,l v,r v⟩

end Bottom
end Continuum.Preparation
end
