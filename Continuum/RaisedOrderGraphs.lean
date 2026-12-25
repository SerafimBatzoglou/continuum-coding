import Continuum.RaisedCompareGuards

/-! # Realizing the ordering and rank map as sets of ordered pairs -/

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

open Language.Matrix (add)
open Iteration.Final
variable {F : Language.Matrix (Params m)}

variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}
variable {H : Obj P → Value P}

def binary (X Y : Obj P) (f : Obj P → Obj P → Value P) : Obj P :=
  .mk (X.type × Y.type) (fun t => bSet.pair (X.func t.1) (Y.func t.2))
    (fun t => X.bval t.1 ⊓ (Y.bval t.2 ⊓ f (X.func t.1) (Y.func t.2)))

theorem binary_mem {X Y : Obj P} {f : Obj P → Obj P → Value P}
    (ext : ∀ u v x y q, q ≤ p → (u =ᴮ x).atCond q → (v =ᴮ y).atCond q →
      (f u v).atCond q → (f x y).atCond q)
    (bounds : ∀ u v q, q ≤ p → (f u v).atCond q → (u ∈ᴮ X ⊓ v ∈ᴮ Y).atCond q) :
    (bSet.pair x y ∈ᴮ binary X Y f).atCond p ↔ (f x y).atCond p := by
  rw [raw_member]
  constructor
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,d,j,⟨_,_,b⟩,e⟩ := h q l
    have eq := SmallName.pair_eq e
    exact ⟨r,d,ext _ _ _ _ _ (d.trans l) (eq_flip eq.1) (eq_flip eq.2) b⟩
  · intro h q l
    have m := bounds _ _ _ le_rfl h
    obtain ⟨r,d,i,g,e⟩ := (raw_member ..).mp m.1 q l
    obtain ⟨s,k,j,b,u⟩ := (raw_member ..).mp m.2 r (d.trans l)
    have sp := k.trans (d.trans l)
    have a := Value.down _ k e
    exact ⟨s,k.trans d,(i,j),⟨Value.down _ k g,b,ext _ _ _ _ s sp a u (Value.down _ sp h)⟩,
      pair_of_eq a u⟩

def enumerated (G : NodeAt (m+1) → Obj P → Value P) (b x : Obj P) :=
  ⨆ i, b =ᴮ (atOrd P m i).val ⊓ G i x

variable (a : ListAt p D G)
include a

theorem ListAt.bounded (c : Certified p G φ) (cap : CollectsAt (width m) P)
    (l : q ≤ p) (h : (D x).atCond q) : (x ∈ᴮ domain (width m) P).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,g⟩ := (some_at ..).mp (a.onto _ _ l h) r d
  obtain ⟨t,b,y,_,e,_⟩ := c.give i _ s (k.trans (d.trans l)) g s le_rfl
  exact ⟨t,b.trans k,mem_subst (eq_flip e) (eq_refl _ _)
    (y.property.in_domain_at (infinite m) cap le_rfl _)⟩

theorem ListAt.as_relation (bound : ∀ x q, q ≤ p → (D x).atCond q →
    (x ∈ᴮ domain (width m) P).atCond q) :
    ∃ E : Obj P, ∀ x y, Same p (bSet.pair x y ∈ᴮ E) (earlier G x y) := by
  refine ⟨binary (domain (width m) P) (domain (width m) P) (earlier G),fun x y q l =>
    binary_mem ?_ ?_⟩
  · intro u v x y r d e b h
    have t := a.earlier_subst (d.trans l) b h
    apply Value.regular
    intro s k
    obtain ⟨z,o,i,m,f⟩ := (some_at ..).mp t s k
    obtain ⟨w,j,c,lt,g⟩ := initial_at.mp m z le_rfl
    have wr := j.trans (o.trans k)
    exact ⟨w,j.trans o,pick_at i ⟨pick_at (⟨c,lt⟩ : Set.Iio i)
      (a.ext _ _ _ w (wr.trans (d.trans l)) g (Value.down _ wr e)),Value.down _ j f⟩⟩
  · intro u v r d h
    have rp := d.trans l
    have t := a.typed rp h
    exact ⟨bound u r rp t.1,bound v r rp t.2⟩

theorem ListAt.as_function (bound : ∀ x q, q ≤ p → (D x).atCond q →
    (x ∈ᴮ domain (width m) P).atCond q) :
    ∃ E : Obj P, ∀ b x, Same p (bSet.pair b x ∈ᴮ E) (enumerated G b x) := by
  refine ⟨binary (topSet P (m+1)) (domain (width m) P) (enumerated G),fun b x q l =>
    binary_mem ?_ ?_⟩
  · intro u v x y r d e b h
    apply (some_at ..).mpr
    intro s k
    obtain ⟨z,o,i,m,f⟩ := (some_at ..).mp h s k
    have zr := o.trans k
    exact ⟨z,o,i,eq_trans (eq_flip (Value.down _ zr e)) m,
      a.ext _ _ _ z (zr.trans (d.trans l)) f (Value.down _ zr b)⟩
  · intro u v r d h
    apply Value.regular
    intro s k
    obtain ⟨z,o,i,m,f⟩ := (some_at ..).mp h s k
    have zp := o.trans (k.trans (d.trans l))
    exact ⟨z,o,mem_subst (eq_flip m) (eq_refl _ _) (mem_lt i.toOrd.property z),
      bound v z zp (a.valid _ _ _ zp f)⟩

end Continuum.FiniteHeight.Raised
end
