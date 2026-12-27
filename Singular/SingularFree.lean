import SingularLift
namespace SingularProduct
open Continuum LevelTree Cardinal Set
variable {ρ θ : Cardinal.{0}} {L : LevelTree ρ}

/-- Chain condition in products of cones with specified roots. The empty
    product is included, for which this is just the one-element order. -/
def ConeCC {A : Type} (r : A → L.Node) :=
  ∀ {I : Type}, ρ ≤ #I → ∀ x : I → A → L.Node, (∀ i a, x i a ≤ r a) →
    ∃ i j, i ≠ j ∧ ∀ a, Compatible (x i a) (x j a)

def Free (θ : Cardinal.{0}) {ρ : Cardinal.{0}} (L : LevelTree ρ) : Prop :=
  ∀ {A : Type}, #A < θ → ∀ r : A → L.Node, Function.Injective r →
    (∀ i j, (r i).height = (r j).height) → ConeCC r

theorem spread (reg : RegularHeight ρ) (inf : ℵ₀ ≤ θ) (eq : Order.succ θ = ρ)
    (pow : ∀ ν < θ, θ ^ ν ≤ θ) (norm : L.Normal) (free : Free θ L)
    (thin : ∀ i, #(L.level i) ≤ θ) {A : Type} (sz : #A < θ)
    (r : A → L.Node) (sep : ∀ i j, i ≠ j → Incompatible (r i) (r j)) :
    ConeCC r := by
  intro I big x below
  obtain ⟨γ,high⟩ := reg.strict_bound (sz.trans_le ((Order.le_succ _).trans_eq eq))
    (fun i => (r i).height)
  have cut (i : I) (a : A) : ∃ y z : L.Node, y ≤ x i a ∧ y ≤ z ∧
      z.height = γ ∧ z ≤ r a := by
    rcases le_or_gt γ (x i a).height with ge|lt
    · obtain ⟨z,h,k⟩ := (x i a).project ge
      have p : z ≤ r a := Or.inr (Node.pred_of_lt
        ⟨x i a,below i a,k⟩ ((high a).trans_eq h.symm))
      exact ⟨_,z,le_rfl,k,h,p⟩
    · obtain ⟨y,l,h⟩ := norm (x i a) γ lt
      exact ⟨y,y,l,le_rfl,h,l.trans (below i a)⟩
  choose y z yx yz height zr using cut
  let code (i : I) (a : A) : L.level γ := ⟨(z i a).val,by rw [← height i a]; exact (z i a).mem⟩
  have cap : #(A → ↥(L.level γ)) ≤ θ := by
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id]
    exact (power_le_power_right (thin γ)).trans (pow _ sz)
  have large : θ < #(univ : Set I) := by
    rw [mk_univ]
    exact Order.succ_le_iff.mp (eq.le.trans big)
  obtain ⟨s,_,hs,same⟩ := Delta.thin inf univ large code cap
  obtain ⟨o⟩ := mk_ne_zero_iff.mp ((aleph0_pos.trans_le inf).trans hs).ne'
  have agree (i : s) (a : A) : z i.val a = z o.val a :=
    Node.ext (congrArg Subtype.val (congrFun (same _ i.property _ o.property) a))
  have inj : Function.Injective (z o.val) := by
    intro a b e
    by_contra ne
    exact sep a b ne ⟨_,zr o.val a,e.le.trans (zr o.val b)⟩
  obtain ⟨i,j,d,c⟩ := free sz (z o.val) inj (fun i j => (height _ i).trans (height _ j).symm)
    (eq.ge.trans (Order.succ_le_iff.mpr hs)) (fun i : s => y i.val)
    (fun i a => (yz _ _).trans (agree i a).le)
  refine ⟨i.val,j.val,fun e => d (Subtype.ext e),fun a => ?_⟩
  obtain ⟨w,l,k⟩ := c a
  exact ⟨w,l.trans (yx _ _),k.trans (yx _ _)⟩

end SingularProduct
