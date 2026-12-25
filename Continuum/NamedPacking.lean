import Continuum.NumberedStems

/-! # Packing decided iteration conditions into the full bottom product -/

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

abbrev Box (L : LabelsAt P V) (X I : Type) (Z : J → Stem (base 1) → Value P) :=
  PickOrder (base 0) (prior L X I) Z (fun _ => ⊤)

def place (a : Raw (trees t L X pick)) (i : I) := pick (i,a.side i)

def Packed (w : Box L X I Z) (a : Raw (trees t L X pick)) :=
  w.first.1 ≤ a.base ∧ w.supp = place a '' a.supp ∧
  ∀ i ∈ a.supp, w.first.2.val i = some (a.side i) ∧ ∃ m : place a i ∈ w.supp,
    Marks (t.displayed (place a i)) (a.node i) (w.node ⟨_,m⟩) w.first.1.1.first

theorem pack (cl : ShortClosed (base 1) P) (a : Raw (trees t L X pick))
    (p : P) (l : p ≤ a.base.1.first) :
    ∃ w : Box L X I Z, w.first.1.1.first ≤ p ∧ Packed w a := by
  classical
  let D (i : a.supp) (q : P) := ∃ s, Marks (t.displayed (place a i.val)) (a.node i.val) s q
  obtain ⟨q,k,g⟩ := Batch.together G.high cl
    ((lt_aleph0_iff_set_finite.mpr a.fin).trans G.high.unct) p D
    (fun i r _ => decide (t.displayed (place a i.val)) (a.node i.val) r) (fun _ _ _ d h => h.imp fun _ m => m.down d)
  choose f hf using g
  let e (i : a.supp) := place a i.val
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Prod.fst (pick.injective h))
  let u := range e
  have eq : u = place a '' a.supp := by ext j; simp [u,e]
  have sz : #u < base 0 := by
    rw [FiniteHeight.base0,eq]
    exact lt_aleph0_iff_set_finite.mpr (a.fin.image _)
  let side : Cohen I Bool := {
    val i := if i ∈ a.supp then some (a.side i) else none
    fin := a.fin.subset (fun i m => by simpa using m) }
  choose v hv using fun i : u => i.property
  let w : Box L X I Z := {
    first := ((⟨q,a.base.1.part⟩,a.base.2),side)
    supp := u
    small := sz
    node i := f (v i)
    active _ := trivial
    valid i := by
      have ok : (Z (e (v i)) (f (v i))).atCond q := (hf (v i)).valid.1
      rw [hv] at ok
      exact ok }
  refine ⟨w,k,⟨⟨k.trans l,extension_refl _ _⟩,le_rfl⟩,eq,fun i hi => ?_⟩
  let j : u := ⟨place a i,mem_range_self (⟨i,hi⟩ : a.supp)⟩
  have a' : v j = ⟨i,hi⟩ := inj (hv j)
  refine ⟨ite_eq_left hi,j.property,?_⟩
  change Marks (t.displayed (place a i)) (a.node i) (f (v j)) q
  rw [a']
  exact hf ⟨i,hi⟩

end Bottom
end Continuum.Preparation
end
