import SingularLowTransfer
/-! Relative preservation is stated for every ordinal pair below each
condition. Surjectivity and cofinal range have the same truth in the two
orders, including ordinals made cardinals by neither order. -/
noncomputable section
namespace SingularProduct.Moving.Bound
open Continuum Cardinal Set Value Preparation.Batch BooleanTest
variable {I Y J P Q : Type} [Preorder P] [Preorder Q] {p : P} {q : Q}
    {α β : Ordinal.{0}}

def Possible (I : Type) (R : J → Y → Prop) (p : P) :=
  ∃ f : I → Y → Value P, FunctionAt f p ∧ ∀ j, Hit f p (R j)

def onto (α β : Ordinal.{0}) (p : P) := Possible α.ToType (Eq (α := β.ToType)) p
def cof (α β : Ordinal.{0}) (p : P) :=
  Possible α.ToType ((· ≤ ·) : β.ToType → β.ToType → Prop) p

theorem up (π : Projection P Q) {R : J → Y → Prop}
    (h : Possible I R (π.proj p)) : Possible I R p := by
  obtain ⟨f,fn,t⟩ := h
  let g i y := pull π (f i y)
  refine ⟨g,⟨?_,fun _ l i y z => fn.single _ (π.mono l) i y z⟩,?_⟩
  · intro i
    rw [show (⨆ y, g i y) = pull π (⨆ y, f i y) from (pull_join _ _).symm]
    exact fn.total _
  · intro j r l
    obtain ⟨v,k,i,y,d,a⟩ := t j _ (π.mono l)
    obtain ⟨w,b,c⟩ := π.lift r v k
    exact ⟨w,b,i,y,(f i y).down c d,a⟩

theorem old {R : J → Y → Prop} (a : I → Y) (k : ∀ j, ∃ i, R j (a i)) (q : Q) :
    Possible I R q := by
  refine ⟨fun i y => Value.const Q (y = a i),⟨?_,?_⟩,?_⟩
  · exact fun i => (some_at ..).mpr fun t _ => ⟨t,le_rfl,_,rfl⟩
  · exact fun _ _ _ _ _ x y => Eq.trans x (Eq.symm y)
  · intro j t _
    obtain ⟨i,h⟩ := k j
    exact ⟨t,le_rfl,i,a i,rfl,h⟩

theorem target {f : I → Y → Value P} (fn : FunctionAt f p) (i : ℵ₀ ≤ #I) : Nonempty Y := by
  obtain ⟨x⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans_le i).ne'
  obtain ⟨_,_,y,_⟩ := (some_at ..).mp (fn.total x) _ le_rfl
  exact ⟨y⟩

theorem largeOnto (h : ∀ ρ, RegularHeight ρ → #Q < ρ → RegularIn ρ P)
    (inf : ℵ₀ ≤ #α.ToType) (sq : #Q ≤ #α.ToType) (k : onto α β p) (q : Q) :
    onto α β q := by
  obtain ⟨f,fn,d⟩ := k
  let ρ := Order.succ (#α.ToType)
  have l : #α.ToType < ρ := Order.lt_succ _
  have reg : RegularHeight ρ := ⟨isRegular_succ inf,inf.trans_lt l⟩
  rcases le_or_gt (#β.ToType) (#α.ToType) with le|sm
  · have := target fn inf
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp le
    exact old (Function.invFun e) (fun j =>
      ⟨e j,(Function.leftInverse_invFun e.injective j).symm⟩) q
  have cap : #(Index ρ) ≤ #β.ToType := (mk_ord_toType _).le.trans (Order.succ_le_iff.mpr sm)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp cap
  let _ := Index.nonempty reg.unct.le
  let a := Function.invFun e
  have g := push_fn fn a
  exfalso
  apply h _ reg (sq.trans_lt l) α (lt_ord.mpr ((mk_toType α).symm.trans_lt l)) p _
    g.total g.single
  intro j
  obtain ⟨y,equ⟩ := Function.invFun_surjective e.injective j
  apply (some_at ..).mpr
  intro t m
  obtain ⟨r,k,i,z,w,rfl⟩ := d y t m
  exact ⟨r,k,i,(le_iSup (fun u : Ici j => push f a i u.val)
    ⟨a _,equ.ge⟩) r (push_le f a i _ r w)⟩

theorem largeCof (h : ∀ ρ, RegularHeight ρ → #Q < ρ → RegularIn ρ P)
    (inf : ℵ₀ ≤ #α.ToType) (sq : #Q ≤ #α.ToType) (k : cof α β p) (q : Q) :
    cof α β q := by
  obtain ⟨f,fn,d⟩ := k
  obtain ⟨s,hs,sz⟩ := Order.exists_cof_eq β.ToType
  have size := sz.trans (Ordinal.cof_toType β)
  rcases le_or_gt β.cof (#α.ToType) with le|sm
  · obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (size.le.trans le)
    obtain ⟨y⟩ := target fn inf
    obtain ⟨z,m,_⟩ := hs y
    have : Nonempty s := ⟨⟨z,m⟩⟩
    apply old (fun i => (Function.invFun e i).val) _ q
    intro j
    obtain ⟨t,w,b⟩ := hs j
    exact ⟨e ⟨t,w⟩,by rw [Function.leftInverse_invFun e.injective]; exact b⟩
  obtain ⟨e⟩ : Nonempty (Index β.cof ≃ s) :=
    Cardinal.eq.mp ((mk_ord_toType _).trans size.symm)
  have hit (y : β.ToType) : ∃ j, y ≤ (e j).val := by
    obtain ⟨z,hz,l⟩ := hs y
    exact ⟨e.symm ⟨z,hz⟩,by simpa using l⟩
  choose a ha using hit
  have reg : RegularHeight β.cof :=
    ⟨⟨inf.trans sm.le,(Ordinal.cof_ord_cof _).ge⟩,inf.trans_lt sm⟩
  have g := push_fn fn a
  exfalso
  apply h _ reg (sq.trans_lt sm) α (lt_ord.mpr ((mk_toType α).symm.trans_lt sm)) p _
    g.total g.single
  intro j
  obtain ⟨x,hx⟩ := strict (fun k : Iio j => (e k.val).val) (Index.small j)
  apply (some_at ..).mpr
  intro t l
  obtain ⟨r,b,i,y,m,xy⟩ := d x t l
  have fit : j ≤ a y := le_of_not_gt fun bad =>
    (hx ⟨a y,bad⟩).not_ge (xy.trans (ha y))
  exact ⟨r,b,i,(le_iSup (fun u : Ici j => push f a i u.val) ⟨a y,fit⟩) r
    (push_le f a i y r m)⟩

end SingularProduct.Moving.Bound
end
