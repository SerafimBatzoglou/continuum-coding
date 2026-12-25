import Continuum.RaisedRankSelection

/-! # The order type of the listing after discarding repeats -/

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

namespace ListAt

variable (a : ListAt p D G)
include a

theorem early_enough (cap : CollectsAt (width m) P) (i : NodeAt (m+1)) (l : q ≤ p)
    (f : (first G i x).atCond q) :
    (⨆ j : Set.Iic i, clean D G j.val x).atCond q := by
  induction i using (wellFounded_lt (α := NodeAt (m+1))).induction generalizing q x with
  | h i ih =>
    apply Value.regular
    intro r d
    by_contra! none
    have av : (available D G i x).atCond r := by
      refine ⟨a.valid i _ r (d.trans l) (Value.down _ d f.1),?_⟩
      intro s e v
      obtain ⟨t,k,j,b,w⟩ := initial_at.mp v s le_rfl
      exact none t (k.trans e) (pick_at (⟨j,b.le⟩ : Set.Iic i) w)
    obtain ⟨s,e,y,t⟩ := (some_at ..).mp (a.clean_total cap i) r (d.trans l)
    have sp := e.trans (d.trans l)
    have A := clean_valid t
    obtain ⟨u,k,j,g⟩ := (some_at ..).mp (a.first_total sp A.1) s le_rfl
    have up := k.trans sp
    have b := Value.down _ (k.trans (e.trans d)) f
    rcases lt_trichotomy j i with lt|eq|lt
    · obtain ⟨v,o,c,w⟩ := (some_at ..).mp (ih j lt up g) u le_rfl
      exact A.2 v (o.trans k) (pick_at (⟨c.val,c.property.trans_lt lt⟩ : Set.Iio i) w)
    · subst j
      have eq := a.single i y x u up g.1 b.1
      exact none u (k.trans e) (pick_at (⟨i,Set.mem_Iic.mpr le_rfl⟩ : Set.Iic i)
        (a.clean_ext i up (Value.down _ k t) eq))
    · exact clean_earliest (Value.down _ k t) (Value.down _ (k.trans e) av)
        ((a.earlier_iff up b g).mpr lt)

theorem clean_onto (cap : CollectsAt (width m) P) (l : q ≤ p) (h : (D x).atCond q) :
    (⨆ i, clean D G i x).atCond q := by
  apply (some_at ..).mpr
  intro r d
  obtain ⟨s,k,i,b⟩ := (some_at ..).mp (a.first_total l h) r d
  obtain ⟨t,e,j,v⟩ := (some_at ..).mp (a.early_enough cap i (k.trans (d.trans l)) b) s le_rfl
  exact ⟨t,e.trans k,j.val,v⟩

theorem clean_lt (l : q ≤ p) (h : (clean D G i x).atCond q) (k : (clean D G j y).atCond q)
    (lt : i < j) : (earlier G x y).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,e,w|w⟩ := a.total l (clean_valid h).1 (clean_valid k).1 r d
  · exact ⟨s,e,w⟩
  obtain ⟨t,u,b|b⟩ := w s le_rfl
  · have v := u.trans (e.trans d)
    exact ((clean_valid k).2 t v (pick_at (⟨i,lt⟩ : Set.Iio j)
      (a.clean_ext i (v.trans l) (Value.down _ v h) b))).elim
  have v := u.trans (e.trans d)
  exact (clean_earliest (Value.down _ v h) (remains lt.le (Value.down _ v (clean_valid k))) b).elim

theorem clean_order (l : q ≤ p) (h : (clean D G i x).atCond q) (k : (clean D G j y).atCond q) :
    (earlier G x y).atCond q ↔ i < j := by
  refine ⟨fun b => ?_,a.clean_lt l h k⟩
  rcases lt_trichotomy i j with lt|eq|lt
  · exact lt
  · subst j
    exact (a.different l b q le_rfl (a.clean_single l h k)).elim
  · exact (a.different l (a.transitive l b (a.clean_lt l k h lt)) q le_rfl (eq_refl _ _)).elim

/-- A total Boolean bijection on the full initial ordinal, with the
indexed order agreeing with the proper-segment order on every cone. -/
theorem order_type (cap : CollectsAt (width m) P) :
    ∃ B : NodeAt (m+1) → Obj P → Value P, ListAt p D B ∧
      ∀ i j x y q, q ≤ p → (B i x).atCond q → (B j y).atCond q →
        ((x =ᴮ y).atCond q ↔ i = j) ∧ ((earlier G x y).atCond q ↔ i < j) := by
  refine ⟨clean D G,⟨fun i _ _ _ l => a.clean_ext i l,
    fun _ _ _ _ l => a.clean_single l,fun _ _ _ _ h => (clean_valid h).1,
    a.clean_total cap,fun _ _ l => a.clean_onto cap l,a.large⟩,?_⟩
  intro i j x y q l h k
  refine ⟨⟨fun e => ?_,fun eq => by subst j; exact a.clean_single l h k⟩,a.clean_order l h k⟩
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (a.different l (a.clean_lt l h k lt) q le_rfl e).elim
  · exact eq
  · exact (a.different l (a.clean_lt l k h lt) q le_rfl (eq_flip e)).elim

end ListAt

end Continuum.FiniteHeight.Raised
end
