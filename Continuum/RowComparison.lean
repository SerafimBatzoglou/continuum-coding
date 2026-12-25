import Continuum.ReverseBlock

/-! # A cover of each internal power set by the rows of a forced sentence -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Iteration.Final Tower.Full Tower.Eval BooleanTest.Game

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {m n : ℕ}
    {F : Language.Matrix (Params m)}

def enlarge (l : n ≤ m) (X : Points n → Value P) : Points m → Value P :=
  Function.extend (Packing.lift (FiniteHeight.mono l)) X (fun _ => ⊥)

theorem shrink {X Y : Points n → Value P} {l : n ≤ m}
    (h : ((write (enlarge l X)).val =ᴮ (write (enlarge l Y)).val).atCond p) :
    ((write X).val =ᴮ (write Y).val).atCond p := by
  let e := Packing.lift (FiniteHeight.mono l)
  have read (Z : Points n → Value P) (i : Points n) :
      ((points P m).point (e i) ∈ᴮ (write (enlarge l Z)).val) = Z i :=
    (congrFun ((points P m).trace_write (enlarge l Z)) (e i)).trans
      (e.injective.extend_apply _ _ _)
  apply set_ext
  intro i q k
  rw [← read X i,← read Y i]
  exact ⟨mem_subst (eq_refl _ _) (Value.down _ k h),
    mem_subst (eq_refl _ _) (eq_flip (Value.down _ k h))⟩

def rowRelation (F : Language.Matrix (Params m)) (l : n ≤ m) (P : Type) [Preorder P]
    [Nonempty P] : Obj P :=
  bSet.mk ((Points n → Value P) × Index m)
    (fun z => bSet.pair (write z.1).val (atOrd P m z.2).val)
    (fun z => ⨆ d : Entry m P, ⨆ w : Entry m P,
      rowValue F (atOrd P m z.2).val (write (enlarge l z.1)).val d.val w.val)

theorem row_mem {l : n ≤ m} {x : Obj P} {i : Index m} :
    (bSet.pair x (atOrd P m i).val ∈ᴮ rowRelation F l P).atCond p ↔
    dense p fun q => ∃ X : Points n → Value P, ∃ d w : Entry m P,
      (x =ᴮ (write X).val).atCond q ∧
      (rowValue F (atOrd P m i).val (write (enlarge l X)).val d.val w.val).atCond q := by
  rw [raw_member]
  constructor
  · intro h q k
    obtain ⟨r,v,⟨X,j⟩,g,e⟩ := h q k
    obtain ⟨a,b⟩ := SmallName.pair_eq e
    have ij : i = j := SmallName.slot_eq b
    subst j
    obtain ⟨s,u,d,t⟩ := (some_at ..).mp g r le_rfl
    obtain ⟨o,z,w,f⟩ := (some_at ..).mp t s le_rfl
    exact ⟨o,z.trans (u.trans v),X,d,w,Value.down _ (z.trans u) a,f⟩
  · intro h q k
    obtain ⟨r,v,X,d,w,a,g⟩ := h q k
    exact ⟨r,v,(X,i),pick_at d (pick_at w g),pair_of_eq a (eq_refl _ _)⟩



theorem Responds.upper_local (h : Responds F p) (cap : Collects (base m) P) (l : n ≤ m) :
    (SmallName.Internal.compare (bv_powerset (topSet P n)) (topSet P (m+1))).atCond p := by
  apply pick_at (rowRelation F l P)
  rw [topSet,topSet,cover_iff]
  constructor
  · intro x q k a r u
    rw [← le_cone,mem_powerset_iff,le_cone] at a
    let X := (points P n).trace x
    obtain ⟨s,v,i,d,w,t⟩ := h.surjective cap (enlarge l X) r (u.trans k)
    refine ⟨s,v,i,row_mem.mpr fun b f =>
      ⟨b,le_rfl,X,d,w,Value.down _ (f.trans (v.trans u)) (local_set a),Value.down _ f t⟩⟩
  · intro x y i q k _ _ a b
    apply Value.regular
    intro r u
    obtain ⟨s,v,X,d,w,e,t⟩ := row_mem.mp a r u
    obtain ⟨o,z,Y,g,f,j,c⟩ := row_mem.mp b s (v.trans u)
    have eq := h.unambiguous (z.trans (v.trans (u.trans k))) (atOrd P m i)
      (write (enlarge l X)) d w (write (enlarge l Y)) g f (Value.down _ z t) c
    exact ⟨o,z.trans v,eq_trans (Value.down _ z e) (eq_trans (shrink eq) (eq_flip j))⟩

theorem Responds.upper (h : Responds F p) (ccc : CCC P) (l : n ≤ m) :
    (SmallName.Internal.compare (bv_powerset (topSet P n)) (topSet P (m+1))).atCond p :=
  h.upper_local (ccc.collects (aleph0_le_aleph _)) l

end Continuum.FiniteHeight.Template.Boolean
end
