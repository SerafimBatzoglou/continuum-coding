import Continuum.RaisedRank

/-! # The ordinal sum of two adjusted segments from their tagged copies -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Ordinal
open SmallName.Compiled (slot_mem nat_eq const_and)
variable {o w : Ordinal.{0}}

def join (P : Type) [Preorder P] [Nonempty P] (o w : Ordinal.{0}) :
    Coordinates P (o.ToType ⊕ w.ToType) where
  point := Sum.elim (fun i => bSet.pair (ground P (0 : ℕ)) (below P o i))
    (fun j => bSet.pair (ground P (1 : ℕ)) (below P w j))
  apart := by
    rintro (i|i) (j|j) q h
    · exact congrArg Sum.inl ((Coordinates.ord P o).apart (SmallName.pair_eq h).2)
    · exact False.elim (Nat.zero_ne_one (Nat.cast_injective (point_value (SmallName.pair_eq h).1)))
    · exact False.elim (Nat.one_ne_zero (Nat.cast_injective (point_value (SmallName.pair_eq h).1)))
    · exact congrArg Sum.inr ((Coordinates.ord P w).apart (SmallName.pair_eq h).2)

theorem join_small (l : o.card ≤ width m) (r : w.card ≤ width m) (i : o.ToType ⊕ w.ToType) :
    Packed (width m) ((join P o w).point i) := by
  cases i with
  | inl i => exact Packed.pair (infinite m) (small_nat P 0) (Packed.ground_packed (infinite m) _
      ((card_le_card i.toOrd.property.le).trans l))
  | inr j => exact Packed.pair (infinite m) (small_nat P 1) (Packed.ground_packed (infinite m) _
      ((card_le_card j.toOrd.property.le).trans r))

theorem joined (o w : Ordinal.{0}) (p : P) :
    (sumSet (ground P o) (ground P w) (family (join P o w).point)).atCond p := by
  rw [ground_eq P o,ground_eq P w]
  simp only [sumSet,tagged,all_at,inf_at,imp,imp_at]
  refine ⟨?_,?_,?_⟩
  · intro z q l hz
    apply Value.regular
    intro u k
    obtain ⟨a,d,i|i,e⟩ := (family_mem ..).mp hz u k
    · exact ⟨a,d,left_at (pick_at (below P o i) ⟨family_entry _ i a,e⟩)⟩
    · exact ⟨a,d,right_at (pick_at (below P w i) ⟨family_entry _ i a,e⟩)⟩
  · intro x q l hx
    apply (family_mem ..).mpr
    intro u k
    obtain ⟨a,d,i,e⟩ := (family_mem ..).mp hx u k
    exact ⟨a,d,.inl i,pair_of_eq (eq_refl _ _) e⟩
  · intro x q l hx
    apply (family_mem ..).mpr
    intro u k
    obtain ⟨a,d,i,e⟩ := (family_mem ..).mp hx u k
    exact ⟨a,d,.inr i,pair_of_eq (eq_refl _ _) e⟩

theorem compare_tags {o w : Ordinal.{0}} (i j : ℕ) (x : o.ToType) (y : w.ToType) :
    lex P (bSet.pair (ground P i) (below P o x)) (bSet.pair (ground P j) (below P w y)) =
      Value.const P (i < j) ⊔ (Value.const P (i = j) ⊓ (below P o x ∈ᴮ below P w y)) := by
  have e : (ground P i ∈ᴮ ground P j) = Value.const P (i < j) :=
    Value.ext fun p => ⟨fun h => Nat.cast_lt.mp (lt_of_mem h),fun h => mem_lt (Nat.cast_lt.mpr h) p⟩
  rw [← e,← nat_eq]
  exact Reading.lex_val (Reading.lt (m := 0)) Reading.lt _ _ _ _

theorem join_lex (x y : o.ToType ⊕ w.ToType) (p : P) :
    (lex P ((join P o w).point x) ((join P o w).point y)).atCond p ↔
      Sum.Lex (· < ·) (· < ·) x y := by
  cases x <;> cases y <;> simp only [join,Sum.elim_inl,Sum.elim_inr,compare_tags]
  · rw [slot_mem,const_and,const_or]
    constructor
    · rintro (l|⟨_,h⟩)
      · exact (lt_irrefl _ l).elim
      · exact .inl h
    · intro h
      cases h with | inl l => exact Or.inr ⟨trivial,l⟩
  · exact iff_of_true (left_at Nat.zero_lt_one) (.sep _ _)
  · apply iff_of_false _ (by intro h; cases h)
    intro h
    obtain ⟨_,_,l|⟨l,_⟩⟩ := h p le_rfl
    · exact (Nat.not_lt_zero _ l)
    · exact Nat.one_ne_zero l
  · rw [slot_mem,const_and,const_or]
    constructor
    · rintro (l|⟨_,h⟩)
      · exact (lt_irrefl _ l).elim
      · exact .inr h
    · intro h
      cases h with | inr l => exact Or.inr ⟨trivial,l⟩

theorem Computes.addOrd {u z : Γ → Ordinal.{0}} {s : ∀ γ, (u γ).card ≤ base m}
    {j : ∀ γ, (z γ).card ≤ base m} {S : C.Term (fun γ => ord (u γ) (s γ))}
    {T : C.Term (fun γ => ord (z γ) (j γ))} {k : ∀ γ, (u γ + z γ).card ≤ base m}
    (l : o.card ≤ width m) (r : w.card ≤ width m)
    (h : Computes S v (ground P o) p) (g : Computes T v (ground P w) p) :
    Computes (Tagged.add u z (s := s) (t := j) (u := k) S T) v (ground P (o+w)) p := by
  have sz : (o+w).card ≤ width m := by
    rw [card_add]
    exact (add_le_add l r).trans_eq (add_eq_self (infinite m))
  have sm : Packed (width m) (family (join P o w).point) :=
    Packed.of_family (infinite m) _ (by
      rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id,mk_toType,mk_toType,← card_add]
      exact sz) (join_small l r)
  have tp := family_order_type (reads_lex (m := m) P) (join P o w)
    (Sum.Lex (· < ·) (· < ·)) (join_small l r) join_lex sz (by
      rw [type_sum_lex]
      change typeLT o.ToType + typeLT w.ToType = _
      rw [type_toType,type_toType]) p
  unfold Tagged.add
  apply Computes.typeOf (reads_lex P) _ _ (Packed.ground_packed (infinite m) _ sz) tp
  exact Computes.two (sum_realizes P) _ h g sm (joined _ _ p)

end Continuum.FiniteHeight.Raised
end
