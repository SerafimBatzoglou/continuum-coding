import Continuum.NamedDelta

/-! # Predensity on every infinite subfamily selected over the preparation -/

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

namespace Colors
variable {r : Set (Sites V X Y)} {u : I → Raw V X Y}

def support (v : Raw V X Y) : Set (Sites V X Y) :=
  combinedSupport v.1.1.supp (combinedSupport v.1.2.supp v.2.supp)

theorem finite (v : Raw V X Y) : (support v).Finite :=
  (v.1.1.finite.image _).union (((v.1.2.fin.image Sum.inl).union (v.2.fin.image Sum.inr)).image _)

@[simp] theorem atQ (v : Raw V X Y) (x : V) : Sum.inl x ∈ support v ↔ x ∈ v.1.1.supp := by
  simp [support,combinedSupport]
@[simp] theorem inX (v : Raw V X Y) (x : X) : atX x ∈ support v ↔ x ∈ v.1.2.supp := by
  simp [support,combinedSupport,atX]
@[simp] theorem inY (v : Raw V X Y) (x : Y) : atY x ∈ support v ↔ x ∈ v.2.supp := by
  simp [support,combinedSupport,atY]

abbrev Trace (r : Set (Sites V X Y)) :=
  (Σ n : ℕ, (Sum.inl ⁻¹' r : Set V) → Fin n → Bool) ×
    ((atX ⁻¹' r : Set X) → Option Bool) × ((atY ⁻¹' r : Set Y) → Option ℕ)

def trace (r : Set (Sites V X Y)) (v : Raw V X Y) : Trace r :=
  ⟨Q.trace _ v.1.1,fun x => v.1.2.val x.val,fun y => v.2.val y.val⟩

theorem small (f : r.Finite) : Countable (Trace r) := by
  let _ := (f.preimage Sum.inl_injective.injOn).to_subtype
  let _ := (f.preimage (Sum.inr_injective.comp Sum.inl_injective).injOn).to_subtype
  let _ := (f.preimage (Sum.inr_injective.comp Sum.inr_injective).injOn).to_subtype
  unfold Trace atX atY
  infer_instance

def cut (r : Set (Sites V X Y)) (v : Raw V X Y) : Raw V X Y :=
  ((v.1.1.restrict (Sum.inl ⁻¹' r),v.1.2.restrict (atX ⁻¹' r)),v.2.restrict (atY ⁻¹' r))

theorem cut_eq {v w : Raw V X Y} (a : r ⊆ support v) (b : r ⊆ support w)
    (e : trace r v = trace r w) : cut r v = cut r w := by
  have k : v.1.1.restrict (Sum.inl ⁻¹' r) = w.1.1.restrict (Sum.inl ⁻¹' r) :=
    Q.trace_eq (fun x h => (atQ ..).mp (a h)) (fun x h => (atQ ..).mp (b h)) (congrArg Prod.fst e)
  refine Prod.ext (Prod.ext k (Cohen.ext ?_)) (Cohen.ext ?_)
  · funext x
    by_cases h : x ∈ atX ⁻¹' r
    · simpa only [cut,Cohen.restrict,ite_eq_left h,trace] using
        congrFun (congrArg (fun z : Trace r => z.2.1) e) ⟨x,h⟩
    · simp [cut,Cohen.restrict,h]
  · funext x
    by_cases h : x ∈ atY ⁻¹' r
    · simpa only [cut,Cohen.restrict,ite_eq_left h,trace] using
        congrFun (congrArg (fun z : Trace r => z.2.2) e) ⟨x,h⟩
    · simp [cut,Cohen.restrict,h]



theorem cohen_cut {B : Type} (q : Cohen X B) (r : Set X) : q ≤ q.restrict r := by
  intro x m
  by_cases h : x ∈ r
  · simp [Cohen.restrict,h]
  · exact (m (by simp [Cohen.restrict,h])).elim

theorem cohen_merge {B : Type} {q t : Cohen X B} {r : Set X}
    (l : q ≤ t.restrict r) (h : t.supp ∩ q.supp ⊆ r) : Compatible q t := by
  apply Cohen.compat
  intro x hx
  have mem := h ⟨hx.2,hx.1⟩
  have eq : (t.restrict r).val x = t.val x := by simp [Cohen.restrict,mem]
  exact (l x (by change (t.restrict r).val x ≠ none; rw [eq]; exact hx.2)).trans eq

theorem uniform [Nonempty I] (sys : Delta.System (support ∘ u) r univ)
    (same : ∀ i j, trace r (u i) = trace r (u j)) :
    ∃ base, Whole.uniform u base := by
  let i := Classical.arbitrary I
  have eq (j) := cut_eq (sys.1 j trivial) (sys.1 i trivial) (same j i)
  refine ⟨cut r (u i),?_,?_⟩
  · intro j
    rw [← eq j]
    exact ⟨⟨Q.le_restrict _ _,cohen_cut _ _⟩,cohen_cut _ _⟩
  · intro L t sub inf p l
    let v := castLevel (fun _ => ∅) p
    obtain ⟨j,m,w⟩ := Delta.fresh sys sub inf (finite v)
    rw [← eq j] at l
    have a : (u j).1.1.supp ∩ p.1.1.supp ⊆ Sum.inl ⁻¹' r := fun x h =>
      w ⟨(atQ ..).mpr h.1,(atQ v _).mpr h.2⟩
    have b : (u j).1.2.supp ∩ p.1.2.supp ⊆ atX ⁻¹' r := fun x h =>
      w ⟨(inX ..).mpr h.1,(inX v _).mpr h.2⟩
    have c : (u j).2.supp ∩ p.2.supp ⊆ atY ⁻¹' r := fun x h =>
      w ⟨(inY ..).mpr h.1,(inY v _).mpr h.2⟩
    obtain ⟨d,g,k,_⟩ := Q.merge (p := retype L (u j).1.1) (q := p.1.1) l.1.1 a
    obtain ⟨e,o,z⟩ := cohen_merge (q := p.1.2) l.1.2 b
    obtain ⟨f,y,h⟩ := cohen_merge (q := p.2) l.2 c
    exact ⟨j,m,((d,e),f),⟨⟨k,o⟩,y⟩,⟨⟨g,z⟩,h⟩⟩

end Colors
end Continuum.Preparation
end
