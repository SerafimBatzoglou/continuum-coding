import Continuum.BottomInputs

/-! # Tracing the finite forcing, the Cohen part, and the chosen sides -/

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

def finite_rule (L : LabelsAt P V) : TraceRule ℵ₀ (Combined.prior L) V := by
  have size (a : Set V) (h : #a < ℵ₀) : #(Σ n : ℕ, a → Fin n → Bool) ≤ ℵ₀ := by
    let _ := (lt_aleph0_iff_set_finite.mp h).to_subtype
    exact mk_le_aleph0
  refine ⟨fun x => x.part.supp,fun x => lt_aleph0_iff_set_finite.mpr x.part.finite,
    fun r h x => number (size r h) (Q.trace r x.part),?_⟩
  intro a h x y sub e p l k
  let s := x.part.supp ∩ y.part.supp
  let res (t : Σ n : ℕ, a → Fin n → Bool) : Σ n : ℕ, s → Fin n → Bool :=
    ⟨t.1,fun v => t.2 ⟨v.val,sub v.property⟩⟩
  have eq : Q.trace s x.part = Q.trace s y.part :=
    congrArg res ((number (size a h)).injective e)
  have same := Q.trace_eq (r := s) inter_subset_left inter_subset_right eq
  obtain ⟨r,u,v⟩ := Q.compatible_over_root same.symm Subset.rfl
  exact ⟨⟨p,r⟩,⟨l,extension_min u p⟩,⟨k,extension_min v p⟩,le_rfl⟩

def cohen_rule (P X : Type) [Preorder P] :
    TraceRule ℵ₀ (Projection.left P (Cohen X Bool)) X := by
  have size (a : Set X) (h : #a < ℵ₀) : #(a → Option Bool) ≤ ℵ₀ := by
    let _ := (lt_aleph0_iff_set_finite.mp h).to_subtype
    exact mk_le_aleph0
  refine ⟨fun x => x.2.supp,fun x => lt_aleph0_iff_set_finite.mpr x.2.fin,
    fun r h x => number (size r h) (fun i => x.2.val i.val),?_⟩
  intro a h x y sub e p l k
  have eq := (number (size a h)).injective e
  obtain ⟨r,u,v⟩ := Cohen.compat (p := x.2) (q := y.2) (fun i m => congrFun eq ⟨i,sub m⟩)
  exact ⟨(p,r),⟨l,u⟩,⟨k,v⟩,le_rfl⟩

abbrev Base (L : LabelsAt P V) (X : Type) := Combined L × Cohen X Bool
abbrev Data (L : LabelsAt P V) (X I : Type) := Base L X × Cohen I Bool

def head (L : LabelsAt P V) (X : Type) : Projection (Base L X) P :=
  compose (Projection.left _ _) (Combined.prior L)

def prior (L : LabelsAt P V) (X I : Type) : Projection (Data L X I) P :=
  compose (Projection.left _ _) (head L X)

def traces (L : LabelsAt P V) (X I : Type) :
    TraceRule (base 0) (prior L X I) ((V ⊕ X) ⊕ I) := by
  rw [FiniteHeight.base0]
  exact ((finite_rule L).compose (cohen_rule _ _) le_rfl (head L X) (fun _ => rfl)).compose
    (cohen_rule _ _) le_rfl _ (fun _ => rfl)

end Bottom
end Continuum.Preparation
end
