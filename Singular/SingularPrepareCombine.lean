import SingularPrepareSize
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

theorem combine (h : ∀ q ≤ p, ∃ r ≤ q, Possible I R r) : Possible I R p := by
  let U := {q : P | q ≤ p ∧ Possible I R q}
  obtain ⟨A,sub,anti,pred⟩ := antichain U
  choose f fn hit using fun a : A => (sub a.property).2
  let g (i : I) (y : Y) := close fun t => ∃ a : A, t ≤ a.val ∧ (f a i y).atCond t
  have ok {i : I} {y : Y} {a : A} {t : P} (l : t ≤ a.val) (m : (f a i y).atCond t) :
      (g i y).atCond t :=
    fun s k => ⟨s,le_rfl,a,k.trans l,(f a i y).down k m⟩
  have common (q : P) (k : q ≤ p) : ∃ t ≤ q, ∃ a : A, t ≤ a.val := by
    obtain ⟨r,l,d⟩ := h q k
    obtain ⟨a,b,t,j,u⟩ := pred r ⟨l.trans k,d⟩
    exact ⟨t,j.trans l,⟨a,b⟩,u⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i
    apply (some_at ..).mpr
    intro q k
    obtain ⟨t,b,a,l⟩ := common q k
    obtain ⟨r,d,y,m⟩ := (some_at ..).mp ((fn a).total i) t l
    exact ⟨r,d.trans b,y,ok (d.trans l) m⟩
  · intro q _ i x y u v
    obtain ⟨r,d,a,k,m⟩ := u q le_rfl
    obtain ⟨t,b,c,j,n⟩ := v r d
    have e : a = c := Subtype.ext (by_contra fun ne =>
      anti a.property c.property ne ⟨t,b.trans k,j⟩)
    subst c
    exact (fn a).single t j i x y ((f a i x).down b m) n
  intro j q k
  obtain ⟨t,b,a,l⟩ := common q k
  obtain ⟨r,d,i,y,m,e⟩ := hit a j t l
  exact ⟨r,d.trans b,i,y,ok (d.trans l) m,e⟩

theorem reflect {p : P} {t : Set.Iic p} (h : Possible I R t) : Possible I R t.val := by
  obtain ⟨f,fn,m⟩ := h
  let g (i : I) (y : Y) := close fun q : P => ∃ l : q ≤ p, (f i y).atCond ⟨q,l⟩
  have yes (r : Set.Iic p) (i : I) (y : Y) (a : (f i y).atCond r) : (g i y).atCond r.val :=
    fun u k => ⟨u,le_rfl,k.trans r.property,(f i y).down
      (show (⟨u,k.trans r.property⟩ : Set.Iic p) ≤ r from k) a⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,y,d⟩ := (some_at ..).mp (fn.total i) ⟨q,l.trans t.property⟩ l
    exact ⟨r.val,k,y,yes r i y d⟩
  · intro q l i x y a b
    obtain ⟨r,k,d,u⟩ := a q le_rfl
    obtain ⟨z,e,j,v⟩ := b r k
    exact fn.single ⟨z,j⟩ (e.trans (k.trans l)) _ _ _
      ((f i x).down (show (⟨z,j⟩ : Set.Iic p) ≤ ⟨r,d⟩ from e) u) v
  intro j q l
  obtain ⟨r,k,i,y,d,z⟩ := m j ⟨q,l.trans t.property⟩ l
  exact ⟨r.val,k,i,y,yes r i y d,z⟩

end Singular.Wide.Prepare
end
