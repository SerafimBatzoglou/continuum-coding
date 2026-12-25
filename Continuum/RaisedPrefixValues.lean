import Continuum.RaisedCertifiedRows
import Continuum.OrdinalParameters

/-! # Interpreting the proper-prefix formula in the Boolean universe -/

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

variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}


def rowIn (m : ℕ) (φ : Existential FiniteHeight.Entry) (bag b x : Obj P) :=
  ⨆ w : Obj P, w ∈ᴮ bag ⊓ checksRow m φ b x w

def bothWays (m : ℕ) (φ : Existential FiniteHeight.Entry) (A b bag : Obj P) :=
  (⨅ t : Obj P, t ∈ᴮ b ⟹ ⨆ x : Obj P, x ∈ᴮ A ⊓ rowIn m φ bag t x) ⊓
    ⨅ x : Obj P, x ∈ᴮ A ⟹ ⨆ t : Obj P, t ∈ᴮ b ⊓ rowIn m φ bag t x

def prefixCheck (m : ℕ) (φ : Existential FiniteHeight.Entry) (A bag : Obj P) :=
  truth (Prefix.formula φ).check (add (Ideal.inputs (topSet P m) A) bag)

theorem prefix_row {α : Type} (v : α → Obj P) (k b x w : α) :
    truth (Prefix.atRow φ k b x w) v =
      truth φ.check (add (entry (v k) (v b) (v x)) (v w)) := by
  rw [Prefix.atRow,truth_rename]
  apply congrArg (truth φ.check)
  funext i
  rcases i with _|(_|_|_) <;> rfl

theorem prefix_value (A bag : Obj P) :
    prefixCheck m φ A bag =
      ⨆ b : Obj P, b ∈ᴮ bag ⊓ ⨆ f : Obj P, f ∈ᴮ bag ⊓
        (ordinalValue b ⊓ (inj b (topSet P m) f ⊓ bothWays m φ A b bag)) := by
  simp only [prefixCheck,Prefix.formula,Prefix.both,prefix_row,truth_exists,
    truth_ordinal,truth_inj,truth,Matrix.add_none,Matrix.add_some,inj,bothWays,
    rowIn,checksRow]
  rfl

theorem prefix_index (lev : Batch.AdjustedLevels P m) {f : Obj P} (ord : (ordinalValue b).atCond p)
    (sz : (inj b (topSet P m) f).atCond p) : ∃ i : NodeAt (m+1), ∃ q ≤ p,
      (b =ᴮ (atOrd P m i).val).atCond q := by
  obtain ⟨q,l,c,e⟩ := Iteration.Prescribe.decide_ordinal b p ((Internal.ordinal_iff ..).mp ord)
  have lt : c < (Batch.height (m+1)).ord := by
    by_contra! ge
    have cv := (cover_iff ..).mp (inj_subst e (eq_refl _ _) (Value.down _ l sz))
    have mem (i : NodeAt (m+1)) : (slot P i ∈ᴮ ground P c).atCond q :=
      mem_lt (i.toOrd.property.trans_le ge) q
    let R (j : NodeAt m) (i : NodeAt (m+1)) := bSet.pair (slot P i) (slot P j) ∈ᴮ f
    apply no_partial (p := q) (lev.preserved m le_rfl) (Batch.height_strict (Nat.lt_succ_self m)) R
    · intro s d j i k u v
      exact slot_eq (cv.2 _ _ j s d (Value.down _ d (mem i)) (Value.down _ d (mem k)) u v)
    · exact fun i => (some_at ..).mpr (cv.1 _ q le_rfl (mem i))
  refine ⟨Ordinal.ToType.mk ⟨c,lt⟩,q,l,?_⟩
  simpa only [atOrd,Values.pointAt,below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using e

theorem in_prefix (h : (b ∈ᴮ (atOrd P m i).val).atCond p) :
    dense p fun q => ∃ j < i, (b =ᴮ (atOrd P m j).val).atCond q := by
  intro q l
  obtain ⟨r,d,c,w,e⟩ := (mem_ground ..).mp h q l
  let j : NodeAt (m+1) := Ordinal.ToType.mk ⟨c,w.trans i.toOrd.property⟩
  have u : (b =ᴮ (atOrd P m j).val).atCond r := by
    simpa only [j,atOrd,Values.pointAt,below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using e
  have g := mem_subst u (eq_refl _ _) (Value.down _ (d.trans l) h)
  change (below P _ j ∈ᴮ below P _ i).atCond r at g
  rw [Compiled.slot_mem] at g
  exact ⟨r,d,j,g,u⟩

theorem prefix_mem (h : j < i) (p : P) :
    ((atOrd P m j).val ∈ᴮ (atOrd P m i).val).atCond p := by
  change (below P _ j ∈ᴮ below P _ i).atCond p
  rw [Compiled.slot_mem]
  exact h

end Continuum.FiniteHeight.Raised
end
