import SingularWideDecode
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks
open SingularProduct.Moving (Page mark mark_lt mark_inj history place Prefix Agree)
variable {κ : Cardinal.{0}} {M t x r : Z}

inductive Field (κ : Cardinal.{0}) where
  | flag (z : I κ)
  | skip (i : Page κ)
  | cell (i : Page κ) (k y : i.N)

structure Zone (κ : Cardinal.{0}) : Prop where
  singular : κ.IsSingular
  big : ℵ₀ < κ

namespace Zone
variable (u : Zone κ)

def tag := Packing.nat u.big.le
def top (i : Page κ) : I κ :=
  Continuum.Index.ofOrd i.width.ord (ord_lt_ord.mpr (i.little u.singular))
def rowKey (i : Page κ) := (quad u.big.le).rank
  (u.top i,promote (i.little u.singular).le i.x,u.tag 0,u.tag 0)
def atNode (i : Page κ) (k : i.N) :=
  promote (SingularProduct.Moving.succ_lt u.singular (i.little u.singular)).le k

def raw : Field κ → Four κ
  | .flag z => (u.tag 0,z,u.tag 0,u.tag 0)
  | .skip i => (u.tag 1,u.rowKey i,u.tag 0,u.tag 0)
  | .cell i k y => (u.tag 2,u.rowKey i,u.atNode i k,u.atNode i y)

def point (j : Field κ) := (quad u.big.le).rank (u.raw j)
def address (j : Field κ) := pt (u.point j)
theorem inside (j : Field κ) : u.address j ∈ κ.ord.toZFSet := pt_in _
theorem topPt (i : Page κ) : pt (u.top i) = mark i.a := by
  simp only [pt,top,Continuum.Index.rank_ofOrd]
  rfl
theorem nodePt (i : Page κ) (k : i.N) : pt (u.atNode i k) = pt k := promoted _ _
theorem rowInj : Function.Injective u.rowKey := by
  intro i j e
  have h := (quad u.big.le).rank.injective e
  apply pageEq
  · rw [← u.topPt,← u.topPt]
    exact congrArg pt (congrArg Prod.fst h)
  · have k := congrArg pt (congrArg (fun x : Four κ => x.2.1) h)
    simpa only [promoted] using k

theorem nodeInj (i : Page κ) : Function.Injective (u.atNode i) :=
  fun _ _ e => pt_inj (by simpa only [nodePt] using congrArg pt e)

theorem rawInj : Function.Injective u.raw := by
  intro i j e
  cases i <;> cases j <;>
    simp only [raw,Prod.mk.injEq,(u.tag).injective.eq_iff,u.rowInj.eq_iff] at e
  all_goals simp at e
  all_goals try (subst_vars; rfl)
  obtain ⟨rfl,h,k⟩ := e
  rw [u.nodeInj _ h,u.nodeInj _ k]

theorem pointInj : Function.Injective u.point :=
  fun _ _ e => u.rawInj ((quad u.big.le).rank.injective e)
theorem addressInj : Function.Injective u.address :=
  fun _ _ e => u.pointInj (pt_inj e)

end Zone

end Singular.Wide
end
