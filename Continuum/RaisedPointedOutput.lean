import Continuum.RaisedRangeEmbedding

/-! # The decoder computes precisely the pointed collapse or the empty set -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Batch (width height_le infinite height_infinite)
open Values (pointAt at_rank image_value bij_value extFailure downSequence defect Presents RealizesRelation Separated edges)
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)


variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}

variable {f : Obj P} {g h : NodeAt m → Obj P} {i j : NodeAt m}

variable {R : NodeAt m → NodeAt m → Value P}

open Values (Jech32 Jech615 collapse_hypotheses transfer_transitive)

def Answer (p : P) (R : NodeAt m → NodeAt m → Value P) (x : Obj P) :=
  (∃ g, RealizesRelation p R g ∧ (x =ᴮ g (origin m)).atCond p) ∨
  ((defect R).atCond p ∧ (x =ᴮ Template.Boolean.z P).atCond p)

theorem Answer.mono (h : Answer p R x) (l : q ≤ p) : Answer q R x := by
  rcases h with ⟨g,u,w⟩|⟨u,w⟩
  · exact .inl ⟨g,u.mono l,Value.down _ l w⟩
  · exact .inr ⟨Value.down _ l u,Value.down _ l w⟩

theorem Answer.unique (mc : Jech615) (a : Answer p R x) (b : Answer p R y) :
    (x =ᴮ y).atCond p := by
  rcases a with ⟨g,u,w⟩|⟨d,w⟩ <;> rcases b with ⟨h,t,v⟩|⟨e,v⟩
  · obtain ⟨wf,ext⟩ := collapse_hypotheses u.no_defect
    exact eq_trans w (eq_trans (mc.uniqueness p R wf ext g h u t (origin m)) (eq_flip v))
  · exact (u.no_defect p le_rfl e).elim
  · exact (t.no_defect p le_rfl d).elim
  · exact eq_trans w (eq_flip v)

theorem read_answer (cap : CollectsAt (width m) P)
    (a : (rowCert m (Pointed.formula m) s x).atCond p) :
    dense p fun q => Answer q (m := m) (pairAt s) x := by
  rw [decoder_value cap] at a
  intro q l
  obtain ⟨t,b,r,n,o⟩ := (some_at ..).mp a q l
  have code := (writes_iff.mp n).rev
  obtain ⟨u,d,h|h⟩ := o t le_rfl
  · obtain ⟨w,j,z,c⟩ := (some_at ..).mp h u le_rfl
    obtain ⟨y,k,f,tr,bj,mem,link,resp⟩ := (some_at ..).mp c w le_rfl
    obtain ⟨g,inj,graph⟩ := on_collapse_graph bj
    have eq := (graph.links (origin m) x y le_rfl mem).mp link
    have map := (respects_iff.mp resp).join graph.edge
    have yt := k.trans (j.trans d)
    exact ⟨y,yt.trans b,.inl ⟨g,⟨inj,transfer_transitive ((transitive_iff ..).mp tr) graph.range,
      (code.mono yt).join map⟩,eq⟩⟩
  · exact ⟨u,d.trans b,.inr ⟨(code.rev.mono d).bad h.1,h.2⟩⟩

theorem write_answer (cap : CollectsAt (width m) P) (a : Answer p (m := m) (pairAt s) x) :
    (rowCert m (Pointed.formula m) s x).atCond p := by
  rw [decoder_value cap]
  obtain ⟨r,eq⟩ := relation_surjective (m := m) le_rfl (pairAt (m := m) (P := P) s)
  refine pick_at r ⟨writes_iff.mpr (by rw [eq]; exact .refl _ _),?_⟩
  rcases a with ⟨g,t,w⟩|⟨d,v⟩
  · apply left_at
    apply (some_at ..).mpr
    intro q l
    obtain ⟨y,k,z,f,u⟩ := pack_relation t cap q l
    have ny := t.mono (k.trans l)
    have mem := mem_subst (eq_flip (Value.down _ (k.trans l) w)) (eq_refl _ _) (u.image (origin m))
    refine ⟨y,k,z,pick_at f ⟨(transitive_iff ..).mpr (transfer_transitive ny.tr (eq_flip u.range)),
      u.bijection ny.inj,mem,(u.links _ _ _ le_rfl mem).mpr (Value.down _ (k.trans l) w),
      respects_iff.mpr ?_⟩⟩
    rw [eq]
    exact ny.rel.join u.edge.rev
  · rw [eq]
    exact right_at ⟨d,v⟩



theorem answer_total (mc : Jech615) (cap : CollectsAt (width m) P) (s : Obj P) (p : P) :
    (⨆ x : Candidates (width m) P, rowCert m (Pointed.formula m) s x.val).atCond p := by
  apply (some_at ..).mpr
  intro q _
  let R := pairAt (m := m) s
  obtain ⟨t,b,h|h⟩ := Value.casesAt (defect R) q
  · exact ⟨t,b,⟨_,small_nat P 0⟩,write_answer cap (.inr ⟨h,eq_refl _ _⟩)⟩
  · obtain ⟨wf,ext⟩ := collapse_hypotheses (R := R) h
    obtain ⟨u,d,g,a⟩ := mc.existence t R wf ext t le_rfl
    obtain ⟨y,k,x,w⟩ := small_relation a cap (origin m) u le_rfl
    exact ⟨y,k.trans (d.trans b),x,write_answer cap (.inl ⟨g,a.mono k,eq_flip w⟩)⟩

theorem answer_single (mc : Jech615) (cap : CollectsAt (width m) P)
    (a : (rowCert m (Pointed.formula m) s x).atCond p)
    (b : (rowCert m (Pointed.formula m) s y).atCond p) : (x =ᴮ y).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,d,u⟩ := read_answer cap a q l
  obtain ⟨v,k,w⟩ := read_answer cap b r (d.trans l)
  exact ⟨v,k.trans d,Answer.unique mc (u.mono k) w⟩

theorem answer_onto (lev : Batch.AdjustedLevels P m) (cb : Jech32) (cap : CollectsAt (width m) P)
    (x : Candidates (width m) P) (p : P) :
    (⨆ s : Candidates (width m) P, powerDomain m s.val ⊓
      rowCert m (Pointed.formula m) s.val x.val).atCond p := by
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,b,g,t,w⟩ := rooted_presentation lev cb p x.property q l
  obtain ⟨s,sub,e⟩ := pair_onto (edges g)
  have h : Answer r (m := m) (pairAt s.val) x.val := by
    rw [show pairAt s.val = edges g from e]
    exact .inl ⟨g,t,w⟩
  exact ⟨r,b,s,by rw [sub]; trivial,write_answer cap h⟩

theorem pointed_decoder (lev : Batch.AdjustedLevels P m) (mc : Jech615) (cb : Jech32) (cap : CollectsAt (width m) P) (p : P) :
    DecodesAt p m (Pointed.formula m) :=
  ⟨fun s q _ _ => answer_total mc cap s.val q,
    fun _ _ _ _ _ _ => answer_single mc cap,fun x => answer_onto lev cb cap x p⟩

end Continuum.FiniteHeight.Raised
end
