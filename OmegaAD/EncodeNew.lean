import OmegaAD.Refinement

/-! Every new input in the proper model has bounded prefixes in
the old table. The map on names below is independent of how a
prefix is decided. -/
noncomputable section
namespace OmegaAD.Space
open Continuum Value Set Cardinal Forcing
variable {P : Type} [Preorder P] {e : Table} {C : Bits} {p q : P}

def cell (e : Table) (z : Name P) (x : I × I × Bool) : Value P :=
  const P (e.len x.2.1 x.1) ⊓
    ((⨅ j : Iio x.1, bi (z j.val) (const P (j.val ∈ e.word x.2.1))) ⊓
      bi (z x.1) (const P (x.2.2 = true)))

def push (e : Table) (z : Name P) : Name P :=
  Function.extend coords.mark (cell e z) (fun _ => ⊥)

theorem off (e : Table) (z : Name P) {x} (m : x ∉ range coords.mark) :
    push e z x = ⊥ := by
  classical
  simp [push,Function.extend,show ¬∃ y, coords.mark y = x from m]

theorem at_mark (e : Table) (z : Name P) (a i : I) (t : Bool) :
    (push e z (coords.mark (a,i,t))).atCond p ↔
      e.len i a ∧ Initial z (e.word i) a p ∧ ∀ q ≤ p, (z a).atCond q ↔ t = true := by
  rw [push,coords.mark.injective.extend_apply]
  simp only [cell,inf_at,all_at,bi_at]
  exact ⟨fun ⟨h,k,d⟩ => ⟨h,fun j l => k ⟨j,l⟩,d⟩,
    fun ⟨h,k,d⟩ => ⟨h,fun j => k j.val j.property,d⟩⟩

variable (s : CS.Sound P) (all : ∀ w, e.Covers w)
include s all

theorem total (z : Name P) (p : P) (a : I) :
    ∃ q ≤ p, ∃ i t, (push e z (coords.mark (a,i,t))).atCond q := by
  obtain ⟨q,l,S,d⟩ := s.nn _ (Index.small (inc a)) (fun j => z j.val) p
  let w : Bits := {x | ∃ m : x < inc a, (⟨x,m⟩ : Iio (inc a)) ∈ S}
  have v (j : I) (k : j ≤ a) (r) (m : r ≤ q) : (z j).atCond r ↔ j ∈ w := by
    rw [d ⟨j,Pattern.below_inc.mpr k⟩ r m]
    exact ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => h⟩
  obtain ⟨i,hi,h⟩ := all w a
  obtain ⟨t,ht⟩ := Layout.bit_exists (a ∈ w)
  exact ⟨q,l,i,t,(at_mark ..).mpr ⟨hi,fun j k r m => (v j k.le r m).trans (h j k).symm,
    fun r m => (v a le_rfl r m).trans ht.symm⟩⟩

theorem read (z : Name P) : Read coords (push e z) = z := by
  funext a
  apply Value.ext
  intro p
  rw [Read,some_at]
  constructor
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,k,i,t⟩ := h q l
    exact ⟨r,k,((at_mark ..).mp t).2.2 r le_rfl |>.mpr rfl⟩
  · intro h q l
    obtain ⟨r,k,i,t,w⟩ := total s all z q a
    obtain rfl := (((at_mark ..).mp w).2.2 r le_rfl).mp (Value.down _ (k.trans l) h)
    exact ⟨r,k,i,w⟩

theorem scan (z : Name P) (p : P) : Scan coords false e (push e z) p := by
  refine ⟨fun q _ => total s all z q,?_,?_⟩
  · intro q _ a i t h
    rw [read s all]
    exact (at_mark ..).mp h
  · intro q _ x m
    rw [off _ _ m]
    exact iff_of_false id (fun h => Bool.false_ne_true h.1)

theorem member [Nonempty P] (d : Designated e C P) (z : Name P)
    (v : (fun i => z (ix i (nat 0))) = check P C) : members false (push e z) = ⊤ := by
  have eq : fromRows (push e z) = check P C := by
    unfold fromRows
    rw [read s all]
    exact v
  rw [identified,familyValue,eq,d.after]
  apply Value.ext
  intro p
  refine iff_of_true ⟨trivial,?_,trivial⟩ trivial
  have h := d.after.ge p trivial
  have i := d.unique _ p h
  rw [← eq] at i
  exact (rows_at i).mpr (scan s all z p)

end OmegaAD.Space
