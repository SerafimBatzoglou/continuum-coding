import Continuum.RaisedOccurrence

/-! # Boolean well-order from a possibly redundant listing -/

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

theorem earlier_at :
    (earlier G x y).atCond p ↔
      dense p fun q => ∃ i j, i < j ∧ (first G i x).atCond q ∧ (first G j y).atCond q := by
  constructor
  · intro h q l
    obtain ⟨r,k,j,b,t⟩ := (some_at ..).mp h q l
    obtain ⟨s,d,i,lt,u⟩ := initial_at.mp b r le_rfl
    obtain ⟨v,e,a,m⟩ := starts (fun a => G a x) (pick_at i u) s le_rfl
    have f := first_at.mpr m
    exact ⟨v,e.trans (d.trans k),a,j,(initial_iff f).mp (Value.down _ (e.trans d) b),
      f,Value.down _ (e.trans d) t⟩
  · intro h
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,i,j,lt,a,b⟩ := h q l
    exact ⟨r,k,j,(initial_iff a).mpr lt,b⟩

def Least (G : NodeAt (m+1) → Obj P → Value P) (S : Obj P → Value P) (x : Obj P) :=
  S x ⊓ (⨆ y, S y ⊓ earlier G y x)ᶜ

variable (a : ListAt p D G)
include a

theorem typed (l : q ≤ p) (h : (earlier G x y).atCond q) : (D x ⊓ D y).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,j,_,u,v⟩ := earlier_at.mp h r d
  have t := k.trans (d.trans l)
  exact ⟨s,k,a.valid i x s t u.1,a.valid j y s t v.1⟩

theorem different (l : q ≤ p) (h : (earlier G x y).atCond q) : (x =ᴮ y)ᶜ.atCond q := by
  intro r d e
  obtain ⟨s,k,_,_,lt,u,v⟩ := earlier_at.mp h r d
  exact lt.ne (a.first_index (k.trans (d.trans l)) (Value.down _ k e) u v)

theorem transitive (l : q ≤ p) (h : (earlier G x y).atCond q) (b : (earlier G y z).atCond q) :
    (earlier G x z).atCond q := by
  apply earlier_at.mpr
  intro r d
  obtain ⟨s,k,i,j,lt,u,v⟩ := earlier_at.mp h r d
  obtain ⟨t,o,j',w,m,x',y'⟩ := earlier_at.mp b s (k.trans d)
  have eq := a.first_index (o.trans (k.trans (d.trans l))) (eq_refl _ _) (Value.down _ o v) x'
  subst j'
  exact ⟨t,o.trans k,i,w,lt.trans m,Value.down _ o u,y'⟩

theorem total (l : q ≤ p) (h : (D x).atCond q) (b : (D y).atCond q) :
    (earlier G x y ⊔ (x =ᴮ y ⊔ earlier G y x)).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,u⟩ := (some_at ..).mp (a.first_total l h) r d
  obtain ⟨t,o,j,v⟩ := (some_at ..).mp (a.first_total l b) s (k.trans d)
  have w := o.trans (k.trans (d.trans l))
  have f := Value.down _ o u
  refine ⟨t,o.trans k,?_⟩
  rcases lt_trichotomy i j with lt|eq|lt
  · exact left_at ((a.earlier_iff w f v).mpr lt)
  · subst j
    exact right_at (left_at (a.single i _ _ _ w f.1 v.1))
  · exact right_at (right_at ((a.earlier_iff w v f).mpr lt))

/-- A nonempty subfamily can depend on the generic, and is tested
against all names. Choose the first index still possible below the cone. -/
theorem least (l : q ≤ p) (S : Obj P → Value P)
    (ne : (⨆ x, D x ⊓ S x).atCond q) :
    (⨆ x, D x ⊓ Least G S x).atCond q := by
  let f (i : NodeAt (m+1)) := ⨆ x, first G i x ⊓ S x
  have hit : (⨆ i, f i).atCond q := by
    apply (some_at ..).mpr
    intro r d
    obtain ⟨s,k,x,b,g⟩ := (some_at ..).mp ne r d
    obtain ⟨t,o,i,v⟩ := (some_at ..).mp (a.first_total (k.trans (d.trans l)) b) s le_rfl
    exact ⟨t,o.trans k,i,pick_at x ⟨v,Value.down _ o g⟩⟩
  apply (some_at ..).mpr
  intro r d
  obtain ⟨s,k,i,h,miss⟩ := starts _ hit r d
  obtain ⟨t,o,x,v,b⟩ := (some_at ..).mp h s le_rfl
  have tp := o.trans (k.trans (d.trans l))
  refine ⟨t,o.trans k,x,a.valid _ _ _ tp v.1,b,?_⟩
  intro w u z
  obtain ⟨y,e,c,g,m⟩ := (some_at ..).mp z w le_rfl
  obtain ⟨a',a₁,j,n,b₁,b₂,b₃⟩ := earlier_at.mp m y le_rfl
  have at' := a₁.trans (e.trans u)
  have eq := a.first_index (at'.trans tp) (eq_refl _ _) b₃ (Value.down _ at' v)
  subst n
  exact miss j b₁ _ (at'.trans o) (pick_at c ⟨b₂,Value.down _ a₁ g⟩)

end ListAt

end Continuum.FiniteHeight.Raised
end
