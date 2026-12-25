import Continuum.SingleTrace

/-! # Countable fusion for the actual splitting array over the prepared universe -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (left_at right_at pick_at)
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}
variable {R : Type} [Preorder R] {π : Projection R P} {a : R}
open Grove (Node Levels SingleCC Agree branchAt moveTree agree_iff)
variable {B : Levels P θ ρ}

namespace Arrays
open OrderDual
abbrev Order (P V : Type) := (P × (Index (height 1))ᵒᵈ) × A V
variable {u v w : Order P V}

def ranked (P V : Type) [Preorder P] : Ranked (Order P V) P (height 1) where
  proj a := a.1.1
  mono _ _ h := h.1.1
  lift a p h := ⟨((p,a.1.2),a.2),⟨⟨h,le_rfl⟩,le_rfl⟩,le_rfl⟩
  rank a := ofDual a.1.2
  mono_rank h := h.1.2

theorem onto : Function.Surjective (ranked P V).proj := by
  obtain ⟨i⟩ := Index.nonempty (height_reg 0).unct.le
  exact fun p => ⟨((p,toDual i),A.make ∅ countable_empty (fun _ => Classical.choice mu_nonempty)),rfl⟩

theorem decide (h : NoLists P) (small : #I < height 1) (f : I → P) (p : P) :
    ∃ q ≤ p, ∀ i, Compatible q (f i) → (cone (f i)).atCond q := by
  obtain ⟨q,l,t⟩ := h small (fun i => lit (cone (f i))) p (by
    intro i
    apply (some_at ..).mpr
    intro r _
    obtain ⟨s,d,u|u⟩ := (cone (f i)).casesAt r
    · exact ⟨s,d,true,u⟩
    exact ⟨s,d,false,u⟩)
  refine ⟨q,l,?_⟩
  rintro i ⟨z,d,e⟩
  obtain ⟨b,m⟩ := t i
  cases b
  · exact False.elim ((show (cone (f i))ᶜ.atCond q from m) z d (fun _ l => ⟨_,le_rfl,l.trans e⟩))
  exact m

theorem compatible {U : Set (Order P V)} (co : (ranked P V).Coherent U)
    (x y : U) (hx : (cone x.val.1.1).atCond p) (hy : (cone y.val.1.1).atCond p) :
    Compatible x.val.2 y.val.2 := by
  obtain ⟨q,l,e⟩ := hx p le_rfl
  obtain ⟨r,o,k⟩ := hy q l
  have one (a b : U) (l : r ≤ a.val.1.1) (d : r ≤ b.val.1.1)
      (h : (ranked P V).rank a.val ≤ (ranked P V).rank b.val) : b.val.2 ≤ a.val.2 := by
    exact (co _ a.property _ b.property h ((r,b.val.1.2),b.val.2)
      ⟨⟨d,le_rfl⟩,le_rfl⟩ l).2
  have rd := o.trans e
  rcases le_total ((ranked P V).rank x.val) ((ranked P V).rank y.val) with d|d
  · exact ⟨_,one x y rd k d,le_rfl⟩
  exact ⟨_,le_rfl,one y x k rd d⟩



theorem fuses (h : NoLists P) (c : CollectsAt (width 0) P) :
    (ranked P V).Fuses (width 0) := by
  refine ⟨infinite _,rfl,c,?_⟩
  intro U co small a ha p l
  obtain ⟨q,d,e⟩ := decide h small (fun x : U => x.val.1.1) p
  let S := {x : U | Compatible q x.val.1.1}
  have count : Countable U := mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp small)
  obtain ⟨g,b,_⟩ := A.amalgamate (fun x : S => x.val.val.2) (fun x y =>
    compatible co x.val y.val (e x.val x.property) (e y.val y.property))
  obtain ⟨i,t⟩ := (height_reg 0).strict_bound small (fun x : U => ofDual x.val.1.2)
  refine ⟨((q,toDual i),g),d,?_⟩
  intro x m w
  have k := t ⟨x,m⟩
  exact ⟨k,fun y z u => ⟨⟨u,k.le.trans z.1.2⟩,z.2.trans (b ⟨⟨x,m⟩,w⟩)⟩⟩

end Arrays

end Continuum.Preparation.Batch
end
