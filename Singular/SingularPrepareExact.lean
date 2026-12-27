import SingularPrepareLevel
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


open SingularProduct.Moving.Bound
variable {R : J → Y → Prop}

theorem groundPossible {B Q : Type} [Preorder Q] (h : Possible I R p)
    (inf : ℵ₀ ≤ #B) (lt : #I ≤ #B) (sm : #P ≤ #B) (ne : ℵ₀ ≤ #I)
    (q : Q) : Possible B R q := by
  classical
  obtain ⟨f,fn,d⟩ := h
  obtain ⟨a⟩ := target fn ne
  let S := {t : I × P // t.2 ≤ p ∧ ∃ y, (f t.1 y).atCond t.2}
  have m : #S ≤ #B := by
    refine (mk_le_of_injective (Subtype.val_injective (p := fun t : I × P =>
      t.2 ≤ p ∧ ∃ y, (f t.1 y).atCond t.2))).trans ?_
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' lt sm).trans_eq (mul_eq_self inf)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp m
  choose g k using fun t : S => t.property.2
  have : Nonempty Y := ⟨a⟩
  let b := Function.extend e g (fun _ => a)
  have eq : b ∘ e = g := funext fun t => e.injective.extend_apply g (fun _ => a) t
  apply old b _ q
  intro j
  obtain ⟨r,l,i,y,u,z⟩ := d j p le_rfl
  let t : S := ⟨(i,r),l,y,u⟩
  have ey := fn.single r l i (g t) y (k t) u
  exact ⟨e t,by rw [show b (e t) = y from (congrFun eq t).trans ey]; exact z⟩

def stretch (ν Δ : Cardinal.{0}) (α : Ordinal.{0}) :=
  if ν.ord ≤ α ∧ α < Δ.ord then Δ.ord else α

theorem precise (inf : ℵ₀ ≤ ν) (lt : ν ≤ Δ) (reg : RegularIn ν P)
    (sz : #(Cond P ν Δ) ≤ Δ) (c : Cond P ν Δ) (α : Ordinal.{0}) (R : J → Y → Prop) :
    Possible α.ToType R c ↔ Possible (stretch ν Δ α).ToType R c.base := by
  rcases lt_or_ge α ν.ord with l|l
  · rw [stretch,ite_eq_right (fun k => l.not_ge k.1)]
    exact short reg ((mk_toType α).trans_lt (lt_ord.mp l))
  have a : ν ≤ α.card := le_of_not_gt (fun m => (lt_ord.mpr m).not_ge l)
  have ai := inf.trans (a.trans_eq (mk_toType _).symm)
  rcases lt_or_ge α Δ.ord with m|m
  · rw [stretch,ite_eq_left ⟨l,m⟩]
    refine ⟨fun h => groundPossible h ((inf.trans lt).trans_eq (mk_ord_toType _).symm)
      ((mk_toType _).le.trans ((lt_ord.mp m).le.trans_eq (mk_ord_toType _).symm))
      (sz.trans_eq (mk_ord_toType _).symm) ai _,?_⟩
    intro h
    have pos : 0 < Δ.ord := by
      rw [← ord_zero]
      exact ord_lt_ord.mpr (aleph0_pos.trans_le (inf.trans lt))
    have u := collapse inf pos (card_ord _).le c
    have v : onto α ν.ord c := by
      have : Nonempty (Ix ν) := Continuum.Index.nonempty inf
      obtain ⟨e⟩ : Nonempty (Ix ν ↪ α.ToType) := (Cardinal.le_def _ _).mp
        ((mk_ord_toType ν).le.trans (a.trans_eq (mk_toType _).symm))
      exact old (Function.invFun e) (fun y =>
        ⟨e y,(Function.leftInverse_invFun e.injective y).symm⟩) c
    exact composePossible v (composePossible u (up (proj P ν Δ) h))
  rw [stretch,ite_eq_right (fun k => m.not_gt k.2)]
  have b : Δ ≤ α.card := le_of_not_gt (fun i => (lt_ord.mpr i).not_ge m)
  exact ⟨fun h => groundPossible h ai le_rfl (sz.trans (b.trans_eq (mk_toType _).symm)) ai _,
    up (proj P ν Δ)⟩

end Singular.Wide.Prepare
end
