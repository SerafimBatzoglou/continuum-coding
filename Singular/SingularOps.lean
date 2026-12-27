import SingularReflection
import Mathlib.SetTheory.ZFC.VonNeumann

/-! Gödel's ten operations in the order of Jech 13.6, with left triples. -/
noncomputable section
namespace Singular.Godel
open Ordinal Continuum.Language
abbrev Z := ZFSet.{0}
abbrev pr := ZFSet.pair.{0}
abbrev tr (x y z : Z) := pr (pr x y) z

structure House (U : Z) : Prop where
  down : ∀ ⦃x y : Z⦄, x ∈ U → y ∈ x → y ∈ U
  pair : ∀ ⦃x y : Z⦄, x ∈ U → y ∈ U → pr x y ∈ U

variable {U x y z u v w : Z}

theorem largeHouse (t : Z) : ∃ U, House U ∧ t ∈ U := by
  let δ := t.rank + ω
  have lim : Order.IsSuccLimit δ := isSuccLimit_add _ isSuccLimit_omega0
  have h : t.rank < δ := lt_add_of_pos_right _ omega0_pos
  let U := ZFSet.vonNeumann δ
  have duo {x y : Z} (a : x ∈ U) (b : y ∈ U) : ({x,y} : Z) ∈ U := by
    rw [ZFSet.mem_vonNeumann,ZFSet.rank_pair]
    exact max_lt (lim.succ_lt (ZFSet.mem_vonNeumann.mp a))
      (lim.succ_lt (ZFSet.mem_vonNeumann.mp b))
  refine ⟨U,⟨fun _ _ a b => ZFSet.isTransitive_vonNeumann δ _ a b,?_⟩,
    ZFSet.mem_vonNeumann.mpr h⟩
  intro x y a b
  have d : ({x} : Z) ∈ U := by simpa using duo a a
  exact duo d (duo a b)

theorem House.fields (H : House U) (h : pr x y ∈ U) : x ∈ U ∧ y ∈ U := by
  have d : ({x,y} : Z) ∈ U := H.down h (by simp [pr,ZFSet.pair])
  exact ⟨H.down d (by simp),H.down d (by simp)⟩

theorem House.fields3 (H : House U) (h : tr u v w ∈ U) : u ∈ U ∧ v ∈ U ∧ w ∈ U := by
  obtain ⟨d,c⟩ := H.fields h
  exact ⟨(H.fields d).1,(H.fields d).2,c⟩

inductive Op where
  | pair | prod | rel | diff | cap | union | dom | inv | swap | rot
  deriving DecidableEq

def raw (i : Op) (x y z : Z) : Prop :=
  match i with
  | .pair => z = x ∨ z = y
  | .prod => ∃ u ∈ x, ∃ v ∈ y, z = pr u v
  | .rel => ∃ u ∈ x, ∃ v ∈ y, z = pr u v ∧ u ∈ v
  | .diff => z ∈ x ∧ z ∉ y
  | .cap => z ∈ x ∧ z ∈ y
  | .union => ∃ u ∈ x, z ∈ u
  | .dom => ∃ v, pr z v ∈ x
  | .inv => ∃ u v, pr v u ∈ x ∧ z = pr u v
  | .swap => ∃ u v w, tr u w v ∈ x ∧ z = tr u v w
  | .rot => ∃ u v w, tr v w u ∈ x ∧ z = tr u v w

theorem contained (H : House U) (a : x ∈ U) (b : y ∈ U) (i : Op) (h : raw i x y z) : z ∈ U := by
  cases i with
  | pair => rcases h with rfl|rfl <;> assumption
  | prod =>
    obtain ⟨u,d,v,e,rfl⟩ := h
    exact H.pair (H.down a d) (H.down b e)
  | rel =>
    obtain ⟨u,d,v,e,rfl,_⟩ := h
    exact H.pair (H.down a d) (H.down b e)
  | diff => exact H.down a h.1
  | cap => exact H.down a h.1
  | union =>
    obtain ⟨u,d,e⟩ := h
    exact H.down (H.down a d) e
  | dom =>
    obtain ⟨v,d⟩ := h
    exact (H.fields (H.down a d)).1
  | inv =>
    obtain ⟨u,v,d,rfl⟩ := h
    obtain ⟨e,f⟩ := H.fields (H.down a d)
    exact H.pair f e
  | swap =>
    obtain ⟨u,v,w,d,rfl⟩ := h
    obtain ⟨e,f,g⟩ := H.fields3 (H.down a d)
    exact H.pair (H.pair e g) f
  | rot =>
    obtain ⟨u,v,w,d,rfl⟩ := h
    obtain ⟨e,f,g⟩ := H.fields3 (H.down a d)
    exact H.pair (H.pair g e) f

def op (i : Op) (x y : Z) : Z :=
  (Classical.choose (largeHouse (pr x y))).sep (raw i x y)

theorem op_mem (i : Op) : z ∈ op i x y ↔ raw i x y z := by
  unfold op
  have t := Classical.choose_spec (largeHouse (pr x y))
  obtain ⟨hx,hy⟩ := t.1.fields t.2
  exact ZFSet.mem_sep.trans ⟨And.right,fun h => ⟨contained t.1 hx hy i h,h⟩⟩
end Singular.Godel
end
