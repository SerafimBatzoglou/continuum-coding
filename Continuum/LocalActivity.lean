import Continuum.PositiveAdjustment

/-! # Counting the active part of an arbitrary antichain over the adjusted ground -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe SmallName Test
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ} {L : LabelsAt P V}

abbrev CountPool (P : Type) [Preorder P] := Pools P (height 0) (width 0) (height 1)

def naturalRule (P X : Type) [Preorder P] :
    TraceRule ℵ₀ (Projection.left P (Cohen X ℕ)) X := by
  have size (a : Set X) (h : #a < ℵ₀) : #(a → Option ℕ) ≤ ℵ₀ := by
    let _ := (lt_aleph0_iff_set_finite.mp h).to_subtype
    exact mk_le_aleph0
  refine ⟨fun x => x.2.supp,fun x => lt_aleph0_iff_set_finite.mpr x.2.fin,
    fun r h x => number (size r h) (fun i => x.2.val i.val),?_⟩
  intro a h x y sub e p l k
  have eq := (number (size a h)).injective e
  obtain ⟨r,u,v⟩ := Cohen.compat (p := x.2) (q := y.2) (fun i m => congrFun eq ⟨i,sub m⟩)
  exact ⟨(p,r),⟨l,u⟩,⟨k,v⟩,le_rfl⟩

theorem trace_cc (b : CountPool P) (L : LabelsAt P V) :
    (Whole.head L X Y).QuotientCC (height 1) := by
  have f : TraceRule (height 0) (Whole.head L X Y) ((V ⊕ X) ⊕ Y) := by
    exact ((Bottom.finite_rule L).compose (Bottom.cohen_rule _ _) le_rfl
      (Bottom.head L X) (fun _ => rfl)).compose (naturalRule _ _) le_rfl _ (fun _ => rfl)
  let t : Traces (Whole.head L X Y) (height 0) (width 0) ((V ⊕ X) ⊕ Y) :=
    ⟨univ,fun x => ⟨x,le_rfl,mem_univ _⟩,f.supp,f.small,
      fun U h a => f.trace U h a.val,fun _ _ _ _ => f.join _ _ _ _⟩
  intro p x
  exact t.quotient b p x

theorem next_row (b : CountPool P) {W : X → P → Prop}
    (h : Extensible (height 1) p W (· ≠ ·)) (i : Index (height 1))
    (H : Iio i → DecisionRow p W) :
    ∃ z : DecisionRow p W, ∀ j, InOrder (· ≠ ·) (H j) z := by
  let F (r : P) (x : X) := r ≤ p ∧ W x r ∧
    ∀ j (a : (H j).row.dom), Compatible a.val r → (H j).val a ≠ x
  obtain ⟨D,g,v⟩ := Pools.row_select (p := p) F (by
    intro q l
    obtain ⟨r,d,_,s,m,k⟩ := b.capture_rows (b.reduce (Index.small i)) (fun j => (H j).row)
      (fun j a => {(H j).val a}) (fun _ _ => by simp [width,one_le_aleph0])
      (fun _ _ => i) q
    obtain ⟨t,e,x,w,u⟩ := h r (d.trans l) s (m.trans_lt b.gap)
    refine ⟨t,e.trans d,x,e.trans (d.trans l),w,?_⟩
    rintro j a ⟨z,m,n⟩
    exact u _ ((k j a ⟨z,m,n.trans e⟩).2 (mem_singleton _)))
  exact ⟨⟨D,g,fun a => (v a).2.1,fun a => (v a).1⟩,fun j a c => (v c).2.2 j a⟩

theorem active (b : CountPool P) (cc : ρ.QuotientCC (height 1)) {S : Set R}
    (anti : S.Pairwise Incompatible) (p : P) :
    ∃ q ≤ p, ∃ t : Set R, t.Countable ∧ ∀ x ∈ S, Compatible q (ρ.proj x) → x ∈ t := by
  by_contra! bad
  let W (x : S) (q : P) := q ≤ ρ.proj x.val
  have ex : Extensible (height 1) p W (· ≠ ·) := by
    intro q l s h
    have sz : Countable s := mk_le_aleph0_iff.mp (b.reduce h)
    obtain ⟨x,m,⟨r,d,e⟩,k⟩ := bad q l _ (countable_range (fun y : s => y.val.val))
    exact ⟨r,d,⟨x,m⟩,e,fun y g e => k ⟨⟨y,g⟩,congrArg Subtype.val e⟩⟩
  choose step ok using next_row b ex
  let F := wellFounded_lt.fix (C := fun _ : Index (height 1) => DecisionRow p W)
    (fun i g => step i (fun j => g j.val j.property))
  have next (i j) (l : i < j) : InOrder (· ≠ ·) (F i) (F j) := by
    have eq : F j = step j (fun a => F a.val) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact ok j (fun a => F a.val) ⟨i,l⟩
  let Y (i : Index (height 1)) (x : R) := Value.close fun q =>
    ∃ a, q ≤ a.val ∧ ((F i).val a).val = x
  obtain ⟨q,l,k,limit⟩ := cc p Y (by
    intro q _ i x m r k
    obtain ⟨t,d,a,n,rfl⟩ := m r k
    exact ⟨t,d,n.trans ((F i).ok a)⟩) (by
    intro q _ i j ne x y m n z zx zy _
    obtain ⟨r,d,a,ha,rfl⟩ := m q le_rfl
    obtain ⟨o,e,c,hc,rfl⟩ := n r d
    have eq : (F i).val a = (F j).val c := Subtype.ext
      (by_contra fun k => anti ((F i).val a).property ((F j).val c).property k ⟨z,zx,zy⟩)
    rcases lt_or_gt_of_ne ne with v|v
    · exact next i j v a c ⟨o,e.trans ha,hc⟩ eq
    · exact next j i v c a ⟨o,hc,e.trans ha⟩ eq.symm)
  obtain ⟨r,m,t,d,g⟩ := (F k).row.pred q l
  exact (lt_irrefl k) (limit t d k ((F k).val ⟨r,m⟩).val
    (fun s u => ⟨s,le_rfl,⟨r,m⟩,u.trans g,rfl⟩))

end Continuum.Preparation.Batch.Arrays
end
