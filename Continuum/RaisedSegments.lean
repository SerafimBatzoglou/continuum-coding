import Continuum.RaisedFirstOrder

/-! # Proper prefixes and least omitted objects on arbitrary cones -/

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

theorem short (i : NodeAt (m+1)) : #(Set.Iio i) ≤ width m := by
  rw [← Order.lt_succ_iff]
  exact Continuum.Index.small i

variable (a : ListAt p D G)
include a

/-- Even a partial function on a short domain misses some object.
A local choice suffices, since the covering claim would persist. -/
theorem misses (cap : CollectsAt (width m) P) {I : Type} (sm : #I ≤ width m)
    (f : I → Obj P → Value P)
    (unique : ∀ i x y q, q ≤ p → (f i x).atCond q → (f i y).atCond q → (x =ᴮ y).atCond q) :
    (⨆ x, D x ⊓ (⨆ i, f i x)ᶜ).atCond p := by
  obtain ⟨g,hg,inj⟩ := a.large
  apply (some_at ..).mpr
  intro q l
  let S (i : I) := {r : P | r ≤ q ∧ ∃ j, (f i (g j)).atCond r}
  obtain ⟨r,d,t,sub,size,pred⟩ := cap.select (infinite m) sm S q
  let T := Σ i, ↥(t i)
  choose j hit using fun k : T => (sub k.1 k.2.property).2
  have no : ¬ Function.Surjective j := by
    intro h
    have b := (mk_le_of_surjective h).trans size
    rw [mk_ord_toType] at b
    exact (Order.lt_succ _).not_ge b
  unfold Function.Surjective at no
  push Not at no
  obtain ⟨k,o⟩ := no
  refine ⟨r,d,g k,Value.down _ (d.trans l) (hg k),?_⟩
  intro s e w
  obtain ⟨v,b,i,m⟩ := (some_at ..).mp w s le_rfl
  obtain ⟨u,n,z,y,x⟩ := pred i v (b.trans e) ⟨b.trans (e.trans d),k,m⟩
  let c : T := ⟨i,u,n⟩
  have zp := y.trans (b.trans (e.trans (d.trans l)))
  exact o c (inj _ _ _ zp (unique _ _ _ _ zp (Value.down _ x (hit c)) (Value.down _ y m)))

theorem proper (cap : CollectsAt (width m) P) (i : NodeAt (m+1)) :
    (⨆ y, D y ⊓ Least G (fun x => (initial G i x)ᶜ) y).atCond p :=
  a.least le_rfl _ (a.misses cap (short i) (fun j => G j.val)
    (fun j => a.single j.val))

theorem initial_typed (l : q ≤ p) (h : (initial G i x).atCond q) : (D x).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,j,_,m⟩ := initial_at.mp h r d
  exact ⟨s,k,a.valid j x s (k.trans (d.trans l)) m⟩

theorem cut (l : q ≤ p) (h : (D y).atCond q)
    (k : (Least G (fun x => (initial G i x)ᶜ) y).atCond q) :
    (initial G i x).atCond q ↔ (earlier G x y).atCond q := by
  constructor
  · intro b
    apply Value.regular
    intro r d
    obtain ⟨s,u,j,f⟩ := (some_at ..).mp (a.first_total l h) r d
    have v := u.trans d
    have ge : i ≤ j := le_of_not_gt fun t => k.1 s v ((initial_iff f).mpr t)
    obtain ⟨w,e,c,t,m⟩ := initial_at.mp b s v
    exact ⟨w,e.trans u,pick_at j ⟨pick_at (⟨c,t.trans_le ge⟩ : Set.Iio j) m,Value.down _ e f⟩⟩
  · intro b
    apply Value.regular
    intro r d
    by_contra! bad
    exact k.2 r d (pick_at x ⟨fun _ e => bad _ e,Value.down _ d b⟩)

theorem endpoint (l : q ≤ p) (h : (first G i y).atCond q) :
    (initial G i x).atCond q ↔ (earlier G x y).atCond q := by
  refine ⟨fun b => pick_at i ⟨b,h⟩,?_⟩
  intro b
  apply Value.regular
  intro r d
  obtain ⟨s,k,j,m,t⟩ := (some_at ..).mp b r d
  have e := a.first_index (k.trans (d.trans l)) (eq_refl _ _) t (Value.down _ (k.trans d) h)
  subst j
  exact ⟨s,k,m⟩

end ListAt

end Continuum.FiniteHeight.Raised
end
