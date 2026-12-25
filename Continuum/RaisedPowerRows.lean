import Continuum.RaisedRankValues

/-! # The forced sentence lists the entire power set -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Preparation.Batch (width infinite height_le)
open Template Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : NodeAt (m+1) → Obj P → Value P}
    {x y z : Obj P} {i j : NodeAt (m+1)}

open Language.Matrix (add)
open Iteration.Final
variable {F : Language.Matrix (Params m)}


def powerRow (F : Language.Matrix (Params m)) (i : NodeAt (m+1)) (x : Obj P) :=
  ⨆ d : Entry m P, ⨆ w : Entry m P, rowValue F (atOrd P m i).val x d.val w.val

def powerDomain (m : ℕ) (x : Obj P) := x ⊆ᴮ topSet P m

theorem row_at :
    (powerRow F i x).atCond p ↔ dense p fun q => ∃ d w : Entry m P,
      (rowValue F (atOrd P m i).val x d.val w.val).atCond q := by
  constructor
  · intro h q l
    obtain ⟨s,k,d,m⟩ := (some_at ..).mp h q l
    obtain ⟨r,a,w,b⟩ := (some_at ..).mp m s le_rfl
    exact ⟨r,a.trans k,d,w,b⟩
  · intro h
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,d,w,b⟩ := h q l
    exact ⟨r,k,d,pick_at w b⟩

theorem sub_congr (e : (x =ᴮ y).atCond p) (h : (x ⊆ᴮ z).atCond p) : (y ⊆ᴮ z).atCond p := by
  rw [subset_unfold',all_at] at h ⊢
  exact fun t => (imp_at ..).mpr fun q l m => (imp_at ..).mp (h t) q l
    (mem_subst (eq_refl _ _) (eq_flip (Value.down _ l e)) m)

theorem replace_row {u v d w : Obj P} (e : (u =ᴮ v).atCond p) (b : (x =ᴮ y).atCond p)
    (h : (rowValue F u x d w).atCond p) : (rowValue F v y d w).atCond p := by
  refine ⟨(Internal.ordinal_iff ..).mpr (ord_eq_subst e ((Internal.ordinal_iff ..).mp h.1)),
    sub_congr b h.2.1,h.2.2.1,truth_subst _ h.2.2.2 ?_⟩
  rintro (j|(_|_|_|_))
  all_goals first | exact e | exact b | exact eq_refl _ _

theorem power_valid (h : (powerRow F i x).atCond p) : (powerDomain m x).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,_,_,b⟩ := row_at.mp h q l
  exact ⟨r,k,b.2.1⟩

variable {n : ℕ} {B : NodeAt (n+2) → StationaryName.Name (Batch.height (n+1)) P}
    {F : Language.Matrix (Params (n+1))}

theorem Interprets.power_list (h : Interprets F B)
    (big : ∃ f : NodeAt (n+2) → Obj P, (∀ i, (powerDomain (n+1) (f i)).atCond p) ∧
      ∀ i j q, q ≤ p → (f i =ᴮ f j).atCond q → i = j) :
    ListAt p (powerDomain (n+1)) (powerRow F) := by
  constructor
  · intro i x y q _ b e
    apply row_at.mpr
    intro r l
    obtain ⟨s,k,d,w,t⟩ := row_at.mp b r l
    exact ⟨s,k,d,w,replace_row (eq_refl _ _) (Value.down _ (k.trans l) e) t⟩
  · intro i x y q l b c
    apply Value.regular
    intro r k
    obtain ⟨s,u,d,w,t⟩ := row_at.mp b r k
    obtain ⟨v,o,e,z,a⟩ := row_at.mp c s (u.trans k)
    let X := write ((points P (n+1)).trace x)
    let Y := write ((points P (n+1)).trace y)
    have ex := Value.down _ o (local_set t.2.1)
    have ey := local_set a.2.1
    have eq := unique (i := atOrd P (n+1) i) (x := X) (y := Y) (d := d) (e := e)
      (w := w) (u := z) h (replace_row (eq_refl _ _) ex (Value.down _ o t))
      (replace_row (eq_refl _ _) ey a)
    exact ⟨v,o.trans u,eq_trans ex (eq_trans eq.1 (eq_flip ey))⟩
  · exact fun _ _ _ _ => power_valid
  · intro i
    apply (some_at ..).mpr
    intro q l
    let j := atOrd P (n+1) i
    have ord : (ordinalValue j.val).atCond q := (Internal.ordinal_iff ..).mpr (ground_ord _ _)
    obtain ⟨r,k,X,d,w,e⟩ := total_rows (i := j) h ord q le_rfl
    exact ⟨r,k,X.val,pick_at d (pick_at w e)⟩
  · intro x q l b
    apply (some_at ..).mpr
    intro r k
    let X := write ((points P (n+1)).trace x)
    obtain ⟨s,u,i,d,w,t⟩ := onto_rows (x := X) h (write_sub _ r) r le_rfl
    obtain ⟨v,o,j,a⟩ := local_ord h.basis i t.1 s le_rfl
    exact ⟨v,o.trans u,j,pick_at d (pick_at w (replace_row a
      (eq_flip (Value.down _ (o.trans (u.trans k)) (local_set b))) (Value.down _ o t)))⟩
  · exact big

end Continuum.FiniteHeight.Raised
end
