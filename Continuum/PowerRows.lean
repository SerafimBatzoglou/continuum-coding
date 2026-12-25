import Continuum.RankValues
import Continuum.FreshSequence

/-! # The forced sentence lists the entire power set -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : Index m → Obj P → Value P}
    {x y z : Obj P} {i j : Index m}

open Language.Matrix (add)
open Iteration.Final Tower.Full
variable {F : Language.Matrix (Params m)}


def powerRow (F : Language.Matrix (Params m)) (i : Index m) (x : Obj P) :=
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

theorem Responds.power_list (h : Responds F p) (cap : Collects (base m) P) :
    ListAt p (powerDomain m) (powerRow F) := by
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
    let X := write ((points P m).trace x)
    let Y := write ((points P m).trace y)
    have ex := Value.down _ o (local_set t.2.1)
    have ey := local_set a.2.1
    have eq := h.unambiguous (o.trans (u.trans (k.trans l))) (atOrd P m i) X d w Y e z
      (replace_row (eq_refl _ _) ex (Value.down _ o t)) (replace_row (eq_refl _ _) ey a)
    exact ⟨v,o.trans u,eq_trans ex (eq_trans eq (eq_flip ey))⟩
  · exact fun _ _ _ _ => power_valid
  · intro i
    apply (some_at ..).mpr
    intro q l
    let j := atOrd P m i
    obtain ⟨r,k,y,b⟩ := h (fun _ => j) q l
    have ord : (ordinalValue j.val).atCond r := (Internal.ordinal_iff ..).mpr (ground_ord _ _)
    exact ⟨r,k,(y .x).val,pick_at (y .d) (pick_at (y .w) ((imp_at ..).mp b.2.1 r le_rfl ord))⟩
  · intro x q l b
    apply (some_at ..).mpr
    intro r k
    obtain ⟨s,u,i,d,w,t⟩ := h.surjective cap ((points P m).trace x) r (k.trans l)
    exact ⟨s,u,i,pick_at d (pick_at w (replace_row (eq_refl _ _)
      (eq_flip (Value.down _ (u.trans k) (local_set b))) t))⟩
  · obtain ⟨X,apart⟩ := h.sequence
    let Y (i : Index m) := enlarge (Nat.zero_le m) (X i)
    exact ⟨fun i => (write (Y i)).val,fun i => write_sub _ _,
      fun i j q l e => apart i j q l (shrink e)⟩

end Continuum.FiniteHeight.Template.Boolean
end
