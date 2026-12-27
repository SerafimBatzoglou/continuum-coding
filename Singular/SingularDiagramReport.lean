import SingularDiagramRead
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

namespace Diagram

variable {a b d x y : O} {s : R}

open Continuum.Index (rank ofOrd rank_lt rank_ofOrd rank_inj)
open BooleanTest (lit)

variable {D : Extra P} {σ : Projection R (Board (labels D))} {f g h i : Path R} {z : O}

variable {F : O → Path R} {M : O → O → R → Prop}

theorem negative_const (P : Type) [Preorder P] (a : Prop) (p : P) :
    (lit (Value.const P a) false).atCond p ↔ ¬a :=
  ⟨fun h => h _ le_rfl,fun h _ _ => h⟩

theorem order_iff (q : Exact σ) (ef : Means σ f b r) (eg : Means σ g x r)
    (eh : Means σ h z r) (y w : O) :
    Read σ r f g h f 4 (decide (y < w)) ↔ (position b x < position b z ↔ y < w) := by
  rw [read_iff q ef eg eh ef]
  by_cases t : y < w
  · rw [decide_eq_true t,iff_true_intro t,iff_true]
    rfl
  rw [decide_eq_false t,iff_false_intro t,iff_false]
  exact negative_const _ _ _

def ChecksOrder (σ : Projection R (Board (labels D))) (F : O → Path R)
    (f : Path R) (M : O → O → R → Prop) (r : R) :=
  ∀ ⦃x y z w t⦄, t ≤ r → M x y t → M z w t →
    Read σ t f (F x) (F z) f 4 (decide (y < w))

theorem compare_iff (q : Exact σ) (e : Means σ f b r) (u : ∀ x < d, Means σ (F x) x r)
    (m : Present d a M r) : ChecksOrder σ F f M r ↔ Sorts b M r := by
  have v {x y z w t} (l : t ≤ r) (g : M x y t) (h : M z w t) :=
    order_iff q (e.down l) ((u x (m.small l g).1).down l) ((u z (m.small l h).1).down l) y w
  exact ⟨fun j _ _ _ _ _ l g h => (v l g h).mp (j l g h),
    fun j _ _ _ _ _ l g h => (v l g h).mpr (j l g h)⟩

def Report (σ : Projection R (Board (labels D))) (F : O → Path R) (f : Path R)
    (a d : O) (M : O → O → R → Prop) (r : R) :=
  d ≤ a ∧ d ≤ K.ord ∧ Fits σ F f d r ∧ Present d a M r ∧ ChecksOrder σ F f M r

theorem Report.sound (q : Exact σ) (e : Means σ f b r) (u : ∀ x < d, Means σ (F x) x r)
    (m : Report σ F f a d M r) : b = a :=
  sameOrdinal ((fits_iff q e u).mp m.2.2.1) m.2.2.2.1
    ((compare_iff q e u m.2.2.2.1).mp m.2.2.2.2)

theorem proper (q : Exact σ) (l : a < limit.ord) (r : R) :
    Report σ (path σ) (path σ a) a (width a) (mapping a) r := by
  have e := path_exact σ l r
  have m := width_small l
  have u (x) (h : x < width a) := path_exact σ ((h.trans_le m).trans below) r
  obtain ⟨t,c⟩ := unmixed a r
  exact ⟨width_le a,m,(fits_iff q e u).mpr rfl,t,(compare_iff q e u t).mpr c⟩

end Diagram
end Singular.Signal
end
