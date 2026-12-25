import Continuum.ColumnNames

/-! # Completing a local enumeration without changing its column names -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}

open Set
variable {a : I} {b : J}


def completeEnum (p : P) (E F : I → J → Value P) (i : I) (j : J) :=
  cone p ⊓ E i j ⊔ (cone p)ᶜ ⊓ F i j

theorem completed {E F : I → J → Value P} (a : BijAt p E) (b : ∀ q, BijAt q F) :
    ∀ q, BijAt q (completeEnum p E F) := by
  intro q
  constructor
  · intro i
    apply (some_at ..).mpr
    intro r _
    obtain ⟨s,k,h|h⟩ := (cone p).casesAt r
    · obtain ⟨t,l,g⟩ := h s le_rfl
      obtain ⟨v,d,j,e⟩ := (some_at ..).mp (a.total i) t g
      exact ⟨v,d.trans (l.trans k),j,left_at ⟨Value.down _ (d.trans l) h,e⟩⟩
    · obtain ⟨t,l,j,m⟩ := (some_at ..).mp ((b s).total i) s le_rfl
      exact ⟨t,l.trans k,j,right_at ⟨Value.down _ l h,m⟩⟩
  · intro j
    apply (some_at ..).mpr
    intro r _
    obtain ⟨s,k,h|h⟩ := (cone p).casesAt r
    · obtain ⟨t,l,g⟩ := h s le_rfl
      obtain ⟨v,d,i,e⟩ := (some_at ..).mp (a.onto j) t g
      exact ⟨v,d.trans (l.trans k),i,left_at ⟨Value.down _ (d.trans l) h,e⟩⟩
    · obtain ⟨t,l,i,m⟩ := (some_at ..).mp ((b s).onto j) s le_rfl
      exact ⟨t,l.trans k,i,right_at ⟨Value.down _ l h,m⟩⟩
  · intro r _ i k j l x y
    obtain ⟨s,d,m|m⟩ := x r le_rfl
    · obtain ⟨t,u,g⟩ := m.1 s le_rfl
      obtain ⟨w,v,n|n⟩ := y t (u.trans d)
      · exact a.exactEq w (v.trans g) _ _ _ _ (Value.down _ (v.trans u) m.2) n.2
      · exact (n.1 w le_rfl (Value.down _ (v.trans u) m.1)).elim
    · obtain ⟨t,u,n|n⟩ := y s d
      · exact (m.1 t u n.1).elim
      · exact (b t).exactEq t le_rfl _ _ _ _ (Value.down _ u m.2) n.2

variable [LinearOrder I] {E F : Index κ → I → Value P} {u v : Index κ}

omit [LinearOrder I] in
theorem complete_bit (i : Index κ) (x : I) (l : q ≤ p) :
    (completeEnum p E F i x).atCond q ↔ (E i x).atCond q := by
  constructor
  · intro m
    apply Value.regular
    intro r k
    obtain ⟨s,d,t|t⟩ := m r k
    · exact ⟨s,d,t.2⟩
    exact (t.1 s le_rfl (fun _ b => ⟨_,le_rfl,b.trans (d.trans (k.trans l))⟩)).elim
  · exact fun a => left_at ⟨fun _ b => ⟨_,le_rfl,b.trans l⟩,a⟩

theorem complete_order (i j : Iio u) (l : q ≤ p) :
    (induced (completeEnum p E F) u i j).atCond q ↔ (induced E u i j).atCond q := by
  simp only [induced,some_at,inf_at]
  refine forall_congr' fun r => forall_congr' fun k => exists_congr fun s =>
    and_congr_right fun d => exists_congr fun x => forall_congr' fun t => forall_congr' fun a =>
      exists_congr fun w => and_congr_right fun b => exists_congr fun y => ?_
  exact and_congr (and_congr (complete_bit _ _ (b.trans (a.trans (d.trans (k.trans l)))))
    (complete_bit _ _ (b.trans (a.trans (d.trans (k.trans l)))))) Iff.rfl

variable [Nonempty P]

theorem complete_column (F : Index κ → I → Value P) (l : q ≤ p)
    (m : (column E u v).atCond q) :
    (column (completeEnum p E F) u v).atCond q := by
  intro r k
  obtain ⟨s,d,g,t,b⟩ := m r k
  refine ⟨s,d,g,⟨t.inj,t.tr,?_⟩,b⟩
  intro i j v e
  exact (complete_order i j (e.trans (d.trans (k.trans l)))).trans (t.rel i j v e)

end Continuum.Preparation.Batch
end
