import SingularParamPlateau
noncomputable section
namespace Singular.Wide.Ordering
open Continuum Language Godel Ranks Syntax Cardinal Ordinal
open Param (Space Record)
variable {κ : Cardinal.{0}} {A : Z}

open Orders (Gets synGets synEval)
abbrev Pos (κ : Cardinal.{0}) := I (Order.succ κ)
structure Canonical (κ : Cardinal.{0}) (a : Z) : Prop extends Record κ a where
  inf : ℵ₀ ≤ κ

theorem topCard (κ : Cardinal.{0}) : κ.ord.toZFSet.card = κ :=
  (card_toZFSet _).trans (card_ord _)

def Raw (k i z W : Z) :=
  ∃ a ∈ W, ∃ t ∈ W, (Read.test queries).eval belongs (slots k a a t) ∧
  ∃ r ∈ W, ∃ w ∈ W, Gets k i r w ∧ ∃ U ∈ W, ∃ D ∈ W, ∃ F ∈ W, Recipe.Eval a r z U D F

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e f : W → Z}
set_option maxHeartbeats 1600000

theorem synRaw (k : Term v a) (i : Term v b) (r : Term v c) (u : Term v d) :
    Built v (fun w => Raw (a w) (b w) (c w) (d w)) := by
  unfold Raw
  repeat' first | apply synGets | apply synEval | apply synFour | matrixStep

theorem gets (inf : ℵ₀ ≤ κ) (i r : Z) : (∃ W, Gets κ.ord.toZFSet i r W) ↔
    ∃ j : Pos κ, pt j = i ∧ listing (inf.trans (Order.le_succ _)) j = r := by
  constructor
  · rintro ⟨W,δ,_,m,⟨f,_,inj⟩,e,_,H,_,F,_,G,_,p,h,t⟩
    have s : δ ∈ (Order.succ κ).ord.toZFSet := (ordMem p.1).mpr
      (Order.lt_succ_iff.mpr (((FiniteHeight.Unified.inject_iff ..).mp ⟨f,inj⟩).trans_eq (topCard κ)))
    obtain ⟨j,rfl⟩ := pt_onto ((ZFSet.isOrdinal_toZFSet _).isTransitive _ s m)
    exact ⟨j,rfl,(programExact (inf.trans (Order.le_succ _)) s p _ m _ h t).symm⟩
  · rintro ⟨j,rfl,rfl⟩
    let δ := insert (pt j) (pt j)
    have o : δ.IsOrdinal := ZFSet.isOrdinal_succ (ZFSet.isOrdinal_toZFSet _)
    have m : pt j ∈ δ := by simp [δ]
    have s : δ ∈ (Order.succ κ).ord.toZFSet := by
      have eq : δ = (Order.succ (Continuum.Index.rank j)).toZFSet := by
        rw [Order.succ_eq_add_one,toZFSet_add_one]
        rfl
      rw [eq,toZFSet_mem_toZFSet_iff]
      exact (isSuccLimit_ord (inf.trans (Order.le_succ _))).succ_lt (Continuum.Index.rank_lt j)
    obtain ⟨H,F,G,p⟩ := programExists (inf.trans (Order.le_succ _)) o s
    obtain ⟨f,inj⟩ := (FiniteHeight.Unified.inject_iff δ κ.ord.toZFSet).mpr
      ((Order.lt_succ_iff.mp ((ordMem o).mp s)).trans_eq (topCard κ).symm)
    refine ⟨{δ,f,∅,H,F,G.a,G.b,G.x,G.y},δ,?_,m,⟨f,?_,inj⟩,∅,?_,H,?_,F,?_,G,?_,p,
      programOnto (inf.trans (Order.le_succ _)) s p j m⟩ <;> simp [Below]


def raw (h : Canonical κ A) := Param.enumerate h.inf A

theorem raw_iff (h : Canonical κ A) (i z : Z) :
    (∃ W, Raw κ.ord.toZFSet i z W) ↔ ∃ j : Pos κ, pt j = i ∧ raw h j = z := by
  constructor
  · rintro ⟨W,a,_,t,_,u,r,_,w,_,q,U,_,D,_,F,_,ev⟩
    have v := ((Read.existsTest queries _ _).mp ⟨t,u⟩).2
    have eq : a = A := h.only _ v
    obtain ⟨j,rfl,rfl⟩ := (gets h.inf i r).mp ⟨w,q⟩
    rw [eq] at ev
    exact ⟨j,rfl,Recipe.unique ev⟩
  · rintro ⟨j,rfl,rfl⟩
    obtain ⟨t,u⟩ := (Read.existsTest queries κ.ord.toZFSet A).mpr
      ⟨ZFSet.isOrdinal_toZFSet _,h.valid⟩
    let r := listing (h.inf.trans (Order.le_succ _)) j
    obtain ⟨w,q⟩ := (gets h.inf (pt j) r).mpr ⟨j,rfl,rfl⟩
    obtain ⟨U,D,F,ev⟩ := Recipe.evalExists A r
    refine ⟨{A,t,r,w,U,D,F},A,?_,t,?_,u,r,?_,w,?_,q,U,?_,D,?_,F,?_,ev⟩ <;> simp

end Singular.Wide.Ordering
end
