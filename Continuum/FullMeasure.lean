import Continuum.MeasureDiagonal

/-! # Normal fine ultrafilters on the full power set in the extension -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Large
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {δ ζ : Cardinal.{0}}
  {x y A B : Obj P}

variable (U : NormalFine δ ζ (Value P))
variable (large : ℵ₀ < δ)

def slice (δ ζ : Cardinal.{0}) (F : Obj P → Value P) :=
  comprehend F (fullDomain δ ζ P)

/-- Every subset in the extension occurs as a slice on the cone
where it is a subset. -/
theorem slice_of_subset (h : (A ⊆ᴮ fullDomain δ ζ P).atCond p) :
    (slice δ ζ (fun x => x ∈ᴮ A) =ᴮ A).atCond p := by
  rw [Internal.eq_iff]
  intro x q l
  rw [slice,comprehend_at B_ext_mem_left]
  rw [subset_unfold',all_at] at h
  exact and_iff_right_of_imp ((imp_at ..).mp (h x) q l)

def diagonalSet (F : Index ζ → Obj P → Value P) (x : Obj P) :=
  ⨆ i, slot P i ∈ᴮ x ⊓ F i x

theorem diagonal_old (F : Index ζ → Obj P → Value P) (d : Domain δ ζ) :
    diagonalSet F (old P d) = ⨆ i : d.val, F i.val (old P d) := by
  apply Value.ext
  intro p
  simp only [diagonalSet,some_at,inf_at,old_slot]
  constructor
  · intro h q l
    obtain ⟨r,k,i,m,b⟩ := h q l
    exact ⟨r,k,⟨i,m⟩,b⟩
  · intro h q l
    obtain ⟨r,k,i,b⟩ := h q l
    exact ⟨r,k,i.val,i.property,b⟩

/-- The measure itself is a set name. Predicates range over all
extensional Boolean predicates, including those with new parameters.
The normality clause is closure of the dual ideal under diagonal unions. -/
structure FullMeasure (δ ζ : Cardinal.{0}) (M : Obj P) : Prop where
  scope : ∀ A : Obj P, A ∈ᴮ M ≤ A ⊆ᴮ fullDomain δ ζ P
  full : fullDomain δ ζ P ∈ᴮ M = ⊤
  complement : ∀ F : Obj P → Value P, B_ext F →
    slice δ ζ (fun x => (F x)ᶜ) ∈ᴮ M = (slice δ ζ F ∈ᴮ M)ᶜ
  complete : ∀ (I : Type), #I < δ → ∀ F : I → Obj P → Value P, (∀ i, B_ext (F i)) →
    slice δ ζ (fun x => ⨅ i, F i x) ∈ᴮ M = ⨅ i, slice δ ζ (F i) ∈ᴮ M
  fine : ∀ i : Index ζ, slice δ ζ (fun x => slot P i ∈ᴮ x) ∈ᴮ M = ⊤
  normal : ∀ F : Index ζ → Obj P → Value P, (∀ i, B_ext (F i)) →
    slice δ ζ (diagonalSet F) ∈ᴮ M ≤ ⨆ i, slice δ ζ (F i) ∈ᴮ M

namespace NormalFine
include large

theorem slice_value (F : Obj P → Value P) (ext : B_ext F) :
    slice δ ζ F ∈ᴮ U.measure = U.U (fun d => F (old P d)) := by
  have e : (fun d : Domain δ ζ => old P d ∈ᴮ slice δ ζ F) = fun d => F (old P d) := by
    funext d
    apply Value.ext
    intro p
    rw [slice,comprehend_at ext,and_iff_right (old_mem d p)]
  apply Value.ext
  intro p
  rw [U.measure_iff large,mass,e,and_iff_right]
  exact le_cone.mp (comprehend_subset _)

theorem on_full_domain (k : δ ≤ ζ) : FullMeasure δ ζ U.measure := by
  constructor
  · exact fun _ p h => ((U.measure_iff large).mp h).1
  · apply top_unique
    intro p _
    refine (U.measure_iff large).mpr ⟨le_cone.mp subset_self,?_⟩
    have e : (fun d : Domain δ ζ => old P d ∈ᴮ fullDomain δ ζ P) = fun _ => ⊤ :=
      funext fun d => top_unique fun q _ => old_mem d q
    rw [mass,e,U.constant]
    trivial
  · intro F e
    rw [U.slice_value large _ (B_ext_neg (h := e)),U.slice_value large F e]
    exact U.complement _
  · intro I s F e
    rw [U.slice_value large _ (B_ext_iInf (h := e)),U.complete I s (fun i d => F i (old P d))]
    exact iInf_congr fun i => (U.slice_value large _ (e i)).symm
  · intro i
    rw [U.slice_value large _ B_ext_mem_right]
    let d : Domain δ ζ := ⟨{i},by rw [mk_singleton]; exact one_lt_aleph0.trans large⟩
    refine top_unique ((U.fine d).ge.trans (U.mono large ?_))
    intro t
    refine iSup_le fun sub => ?_
    exact fun p _ => (old_slot i t p).mpr (sub (Set.mem_singleton i))
  · intro F e
    have ext : B_ext (diagonalSet F) := B_ext_iSup
      (h := fun i => B_ext_inf (B_ext_mem_right (x := slot P i)) (e i))
    rw [U.slice_value large _ ext]
    simp only [diagonal_old]
    exact (U.diagonal large k (fun d i => F i (old P d))).trans_eq
      (iSup_congr fun i => (U.slice_value large _ (e i)).symm)
end NormalFine

end Continuum.Large
end
