import Continuum.BoardConditions

/-! # Simultaneous top-row assignments on the full adjusted address interval -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


def assignment (E : Books κ μ P) (D : Address κ μ → Value P) (S : Set (Address κ μ))
    (h j : Index κ) (x : Bool) :=
  ⨆ b : S, column (E b.val) h j ⊓ lit (D b.val) x

theorem mark (m : b ∈ S) (u : (column (E b) h j).atCond p) (v : (lit (D b) x).atCond p) :
    (assignment E D S h j x).atCond p := pick_at (⟨b,m⟩ : S) ⟨u,v⟩

omit [Nonempty P] in
theorem SeparatedAt_down (sep : SeparatedAt E S h p) (l : q ≤ p) : SeparatedAt E S h q :=
  fun b m c n t => ⟨Value.down _ l (sep b m c n t).1,
    fun i r k => (sep b m c n t).2 i r (k.trans l)⟩

theorem assignment_single (bij : ∀ b p, BijAt p (E b)) (sep : SeparatedAt E S h p)
    (m : (assignment E D S h j x).atCond p) (n : (assignment E D S h j y).atCond p) :
    x = y := by
  obtain ⟨q,l,b,u,t⟩ := (some_at ..).mp m p le_rfl
  obtain ⟨r,k,c,v,d⟩ := (some_at ..).mp n q l
  have s := SeparatedAt_down sep (k.trans l)
  have w := Value.down _ k u
  rcases lt_trichotomy b.val c.val with lt|eq|lt
  · exact (lt_irrefl _ (strict_columns bij s b.property c.property lt w v)).elim
  · obtain rfl := Subtype.ext eq
    exact lit_unique (Value.down _ k t) d
  · exact (lt_irrefl _ (strict_columns bij s c.property b.property lt v w)).elim

theorem assignment_bound (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b)) (sz : #S < κ) (h : Index κ) (p : P) :
    ∃ q ≤ p, ∃ t, ∀ r ≤ q, ∀ j x, (assignment E D S h j x).atCond r → j < t := by
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  let F (b : S) (_ j : Index κ) (q : P) := (column (E b.val) h j).atCond q
  obtain ⟨q,l,t,g,u⟩ := cp S sz F (by
    rintro b _ i j r s m n ⟨w,a,c⟩
    exact column_unique (bij b.val) (Value.down _ a m) (Value.down _ c n)) p o
  refine ⟨q,l,t,?_⟩
  intro r k j x m
  obtain ⟨s,d,b,v,_⟩ := (some_at ..).mp m r le_rfl
  exact u b o g j s (d.trans k) v

end Continuum.Preparation.Batch.TableOrder
end
