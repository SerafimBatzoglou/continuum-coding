import Continuum.NamedOutput

/-! # Reading the named tag on each finite support -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Final (Output K Address length)
open StationaryName
variable {G : Arithmetic (base 0) (base 1)}
    {U : Stems m 1 P} {X : Cells 1 P} {W : Cells m P}

open Iteration.Prescribe
open FiniteHeight.Tower.Syntax (mu)
variable {p : P} {π : Projection P ArrayOrder} {t : Addresses → Mu}

theorem label_congr {V : Type} {s : Set V} {t u : V → Mu} (eq : EqOn t u s)
    (w : V → Mu → Mu) : Labels.label t w s = Labels.label u w s := by
  have e : Labels.charged t w s ↔ Labels.charged u w s := by
    constructor
    · rintro ⟨i,h,g⟩
      exact ⟨i,fun v l => (eq l).symm.trans (h v l),g⟩
    · rintro ⟨i,h,g⟩
      exact ⟨i,fun v l => (eq l).trans (h v l),g⟩
  by_cases h : Labels.charged t w s ∧ {ν | Labels.splits w s ν}.Nonempty
  · rw [Labels.label,Labels.label,dite_eq_left h,dite_eq_left ⟨e.mp h.1,h.2⟩]
  · rw [Labels.label,Labels.label,dite_eq_right h,dite_eq_right (fun a => h ⟨e.mpr a.1,a.2⟩)]

def addressTag (j : Points 1) (b : Bool) := mu (FiniteHeight.Tower.tag (j,b))

theorem tag_inj {j k : Points 1} {a b : Bool} (e : addressTag j a = addressTag k b) :
    j = k ∧ a = b := Prod.mk.inj (FiniteHeight.Tower.tag.injective (mu.injective e))

def marked (X : Cells 1 P) (v : Addresses) (i : Mu) :=
  ⨆ b : {b : Bool // addressTag v.1 b = i}, lit (keyName X v.1) b.val

theorem marked_at {v : Addresses} {i : Mu} :
    (marked X v i).atCond p ↔ ∃ b, addressTag v.1 b = i ∧ (lit (keyName X v.1) b).atCond p := by
  unfold marked
  rw [some_at]
  constructor
  · intro h
    obtain ⟨_,_,b,_⟩ := h p le_rfl
    refine ⟨b,b.property,Value.regular _ fun q l => ?_⟩
    obtain ⟨r,k,c,m⟩ := h q l
    rw [(tag_inj (b.property.trans c.property.symm)).2]
    exact ⟨r,k,m⟩
  · rintro ⟨b,e,h⟩ q l
    exact ⟨q,le_rfl,⟨b,e⟩,Value.down _ l h⟩

theorem marked_unique {v : Addresses} {i j : Mu}
    (a : (marked X v i).atCond p) (b : (marked X v j).atCond p) : i = j := by
  obtain ⟨d,rfl,g⟩ := marked_at.mp a
  obtain ⟨e,rfl,h⟩ := marked_at.mp b
  exact congrArg _ (lit_unique g h)

def keyLabels (π : Projection P ArrayOrder) (X : Cells 1 P) : LabelsAt P Addresses :=
  fun s n => ⨆ t : Addresses → Mu, (⨅ v : s, marked X v (t v)) ⊓ pull π (splitLabels t s n)

theorem keyLabels_at {s : Set Addresses} (known : ∀ v ∈ s, (marked X v (t v)).atCond p)
    (n : ℕ) : (keyLabels π X s n).atCond p ↔ (splitLabels t s n).atCond (π.proj p) := by
  unfold keyLabels
  rw [some_at]
  constructor
  · intro h
    change (pull π (splitLabels t s n)).atCond p
    apply Value.regular
    intro q l
    obtain ⟨r,k,u,a,b⟩ := h q l
    have eq : EqOn t u s := fun v m =>
      marked_unique (Value.down _ (k.trans l) (known v m)) ((all_at ..).mp a ⟨v,m⟩)
    have e : splitLabels t s n = splitLabels u s n := by
      unfold splitLabels
      simp_rw [label_congr eq]
    rw [e]
    exact ⟨r,k,b⟩
  · intro h q l
    exact ⟨q,le_rfl,t,(all_at ..).mpr fun v => Value.down _ l (known _ v.property),
      Value.down (splitLabels t s n) (π.mono l) h⟩

end Continuum.Preparation
end
