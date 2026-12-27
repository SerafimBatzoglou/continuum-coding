import SingularFirstSmall
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


def mark (A : Set P) (y : A → Y) (v : Y) : Value P :=
  close fun t => ∃ i : A, t ≤ i.val ∧ v = y i

theorem marked {A : Set P} {y : A → Y} {a : A} (l : q ≤ a.val) :
    (mark A y (y a)).atCond q :=
  fun r k => ⟨r,le_rfl,a,k.trans l,rfl⟩

theorem markSingle {A : Set P} (anti : A.Pairwise Incompatible)
    {y : A → Y} {x z : Y} (a : (mark A y x).atCond q)
    (b : (mark A y z).atCond q) : x = z := by
  obtain ⟨r,l,i,e,rfl⟩ := a q le_rfl
  obtain ⟨t,k,j,f,rfl⟩ := b r l
  have eq : i = j := Subtype.ext (by_contra fun ne =>
    anti i.property j.property ne ⟨t,k.trans e,f⟩)
  rw [eq]

theorem names {D : P → Y → Prop} (every : ∀ q ≤ p, ∃ r ≤ q, ∃ y, D r y) :
    ∃ f : Y → Value P, (⨆ j, f j).atCond p ∧
      (∀ t x z, (f x).atCond t → (f z).atCond t → x = z) ∧
      ∀ t x, (f x).atCond t → ∃ r ≤ t, ∃ u ≥ r, D u x := by
  let s := {q : P | q ≤ p ∧ ∃ y, D q y}
  obtain ⟨A,sub,anti,pred⟩ := antichain s
  choose y hy using fun a : A => (sub a.property).2
  refine ⟨mark A y,?_,fun _ _ _ => markSingle anti,?_⟩
  · apply (some_at ..).mpr
    intro q k
    obtain ⟨r,l,h⟩ := every q k
    obtain ⟨a,m,t,d,v⟩ := pred r ⟨l.trans k,h⟩
    exact ⟨t,d.trans l,y ⟨a,m⟩,marked (a := ⟨a,m⟩) v⟩
  intro t x h
  obtain ⟨r,k,a,u,rfl⟩ := h t le_rfl
  exact ⟨r,k,a.val,u,hy a⟩

theorem bound (reg : RegularIn ν P) (sm : #I < ν) (D : I → P → Continuum.Index ν → Prop)
    (every : ∀ i, ∀ q ≤ p, ∃ r ≤ q, ∃ j, D i r j) :
    ∃ q ≤ p, ∃ z : Continuum.Index ν, ∀ i, ∀ t ≤ q, ∃ r ≤ t, ∃ u ≥ r, ∃ j < z, D i u j := by
  choose f tot one realize using fun i => names (D := D i) (every i)
  obtain ⟨e⟩ : Nonempty ((#I).ord.ToType ≃ I) := Cardinal.eq.mp (mk_ord_toType _)
  have no := reg _ (ord_lt_ord.mpr sm) p (fun i => f (e i)) (fun i => tot _)
    (fun t _ _ _ _ => one _ t _ _)
  by_contra! bad
  apply no
  intro z
  apply (some_at ..).mpr
  intro q l
  obtain ⟨i,t,k,m⟩ := bad q l z
  obtain ⟨r,d,j,a⟩ := (some_at ..).mp (tot i) t (k.trans l)
  obtain ⟨v,b,u,c,h⟩ := realize i r j a
  have jz : z ≤ j := le_of_not_gt (fun g => m v (b.trans d) u c j g h)
  refine ⟨r,d.trans k,e.symm i,?_⟩
  rw [Equiv.apply_symm_apply]
  exact le_iSup (fun x : Ici z => f i x.val) ⟨j,jz⟩ r a

end Singular.Wide.Prepare
end
