import Continuum.AdjustedSound

/-! # Encoding real vectors and colorings in the adjusted hereditary universe -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Adjusted.Game
open Cardinal Value SmallName SmallName.Internal BooleanTest
open Preparation.Batch (width height infinite height_le FunctionAt)
open Preparation.Batch.Arrays (Domain edgesAt)
open Preparation.Batch.Arrays.Eval (coloring coloring_at avoids embedding ordinalTest)
open BooleanTest.Eval (active edge injection_at orderName)
open BooleanTest.Game (Positions Replies Play Clear left_at right_at pick_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q : P}
    {t : ℕ → Value P} {L : Domain → Domain → Domain → Value P} {c : Domain → Mu → Value P}

namespace Slots
open Coordinates
open BooleanTest.Full (colors)

def Small {I : Type} (A : Coordinates P I) : Prop :=
  #I ≤ width 2 ∧ ∀ i, Packed (width 2) (A.point i)

theorem Small.prod {I J : Type} {A : Coordinates P I} {B : Coordinates P J}
    (a : Small A) (b : Small B) : Small (A.prod B) := by
  have inf := infinite 2
  refine ⟨?_,fun i => Packed.pair inf (a.2 i.1) (b.2 i.2)⟩
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' a.1 b.1).trans_eq (mul_eq_self inf)

theorem numbers (P : Type) [Preorder P] [Nonempty P] : Small (nat P) := by
  have inf := infinite 2
  exact ⟨mk_nat.le.trans inf,fun i => Packed.ground_packed inf _ ((Ordinal.card_le_card
    (Ordinal.natCast_lt_omega0 i).le).trans (Ordinal.card_omega0.le.trans inf))⟩

theorem segment (P : Type) [Preorder P] [Nonempty P] {a : Ordinal.{0}} (l : a.card ≤ width 2) :
    Small (ord P a) := by
  refine ⟨by rw [mk_toType]; exact l,fun i => Packed.ground_packed (infinite 2) _ ?_⟩
  exact (Ordinal.card_le_card i.toOrd.property.le).trans l

theorem large (P : Type) [Preorder P] [Nonempty P] : Small (vertices P) :=
  segment P ((card_ord _).le.trans (height_le 2))

theorem medium (P : Type) [Preorder P] [Nonempty P] : Small (colors P) :=
  segment P ((card_ord _).le.trans (show ℵ₁ ≤ width 2 from by
    rw [← succ_aleph0]
    exact (height_le 1).trans (Preparation.Batch.increasing (by decide : 1 < 2)).le))

theorem Small.write {I : Type} {A : Coordinates P I} (s : Small A) (f : I → Value P) :
    ∃ x : Bag P, A.trace x.val = f :=
  ⟨⟨_,A.packed_write (infinite 2) s.1 s.2 f⟩,A.trace_write f⟩

end Slots
open Slots

def word (u : Obj P) := (Coordinates.nat P).trace u

def reals (s : Obj P) (i : Domain) : Real P :=
  fun a b => ((vertices P).prod ((Coordinates.nat P).prod (Coordinates.nat P))).trace s (i,a,b)

def dye (r : Obj P) (i : Domain) (j : Mu) :=
  ((vertices P).prod (Full.colors P)).trace r (i,j)

theorem words (t : ℕ → Value P) : ∃ u : Bag P, word u.val = t :=
  (numbers P).write t

theorem arrays (x : Domain → Real P) : ∃ s : Bag P, reals s.val = x := by
  obtain ⟨s,e⟩ := ((large P).prod ((numbers P).prod (numbers P))).write
    (fun z => x z.1 z.2.1 z.2.2)
  exact ⟨s,funext fun i => funext fun a => funext fun b => congrFun e (i,a,b)⟩

theorem dyes (c : Domain → Mu → Value P) : ∃ r : Bag P, dye r.val = c := by
  obtain ⟨r,e⟩ := ((large P).prod (medium P)).write (Function.uncurry c)
  exact ⟨r,funext fun i => funext fun j => congrFun e (i,j)⟩

def omission (u s : Obj P) (δ : Mu) :=
  ⨆ r : Bag P, coloring (dye r.val) ⊓
    witness (word u) (edgesAt (reals s) δ) (dye r.val)

def test (P : Type) [Preorder P] [Nonempty P] (i : Mu) :=
  ⨆ u : Bag P, ⨆ s : Bag P,
    (⨆ g, orderName i (word u.val) g) ⊓ ⨅ δ, omission u.val s.val δ

theorem omission_value (cap : CollectsAt (width 2) P) (u s : Obj P) (δ : Mu) :
    omission u s δ = ⨆ c, coloring c ⊓ avoids (word u) (edgesAt (reals s) δ) c := by
  simp only [omission,omission_eq cap]
  refine le_antisymm (iSup_le fun r => le_iSup_of_le (dye r.val) le_rfl) (iSup_le fun c => ?_)
  obtain ⟨r,rfl⟩ := dyes c
  exact le_iSup_of_le r le_rfl

theorem test_value (cap : CollectsAt (width 2) P) (i : Mu) : test P i = ordinalTest P i := by
  simp only [test,omission_value cap,iSup_inf_eq,ordinalTest]
  apply le_antisymm
  · exact iSup_le fun u => iSup_le fun s => le_iSup_of_le (reals s.val)
      (le_iSup_of_le (word u.val) le_rfl)
  · refine iSup_le fun x => iSup_le fun t => ?_
    obtain ⟨s,rfl⟩ := arrays x
    obtain ⟨u,rfl⟩ := words t
    exact le_iSup_of_le u (le_iSup_of_le s le_rfl)

theorem game_eq (cap : CollectsAt (width 2) P) (i : Mu) :
    test P i = Preparation.Batch.Arrays.test P i :=
  (test_value cap i).trans (Preparation.Batch.Arrays.Eval.ordinal_eq _ _)

end Continuum.Adjusted.Game
end
