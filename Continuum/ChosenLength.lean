import Continuum.EventualMaps
import Continuum.LocalTest

/-! # Boolean values on an order with a previously decided ordinal parameter -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation

variable {P R T : Type} [Preorder P] [Preorder R] [Preorder T]
    {π : Projection R P} {a : Value P}

structure ChosenOrder {I : Type} (S : I → Type) where
  idx : I
  cond : S idx

namespace ChosenOrder
variable {I : Type} {S : I → Type} [∀ i, Preorder (S i)]

instance : Preorder (ChosenOrder S) where
  le x y := ∃ e : x.idx = y.idx, (e ▸ x.cond : S y.idx) ≤ y.cond
  le_refl _ := ⟨rfl,le_rfl⟩
  le_trans := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ ⟨e,h⟩ ⟨f,g⟩
    change i = j at e
    change j = k at f
    subst k j
    exact ⟨rfl,le_trans h g⟩

theorem same {i : I} {x y : S i} : mk i x ≤ (mk i y : ChosenOrder S) ↔ x ≤ y :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨rfl,h⟩⟩

def within (S : I → Type) [∀ i, Preorder (S i)] (i : I) : Projection (S i) (ChosenOrder S) where
  proj := mk i
  mono _ _ h := same.mpr h
  lift := by
    rintro x ⟨j,y⟩ ⟨e,h⟩
    change j = i at e
    subst j
    exact ⟨y,h,le_rfl⟩

theorem onto (i : I) : Function.Surjective (alongMap (within S i)) := by
  intro b
  let u : Value (ChosenOrder S) := Value.close fun y => ∃ x : S i, y ≤ mk i x ∧ b.atCond x
  refine ⟨u,Value.ext fun r => ⟨?_,?_⟩⟩
  · intro h
    apply b.regular
    intro s d
    obtain ⟨t,l,x,k,m⟩ := h (mk i s) (same.mpr d)
    obtain ⟨w,a,g⟩ := (within S i).lift s t l
    exact ⟨w,a,b.down (same.mp (g.trans k)) m⟩
  · intro h t d
    exact ⟨t,le_rfl,r,d,h⟩

theorem local_test [Nonempty (ChosenOrder S)] (i : I) [Nonempty (S i)] (j : Mu) (x : S i) :
    (Eval.ordinalTest (ChosenOrder S) j).atCond ⟨i,x⟩ ↔ (Eval.ordinalTest (S i) j).atCond x := by
  rw [← ordinalTest_map (onto (S := S) i)]
  rfl

end ChosenOrder



structure ChoiceName (P I : Type) [Preorder P] where
  value : I → Value P
  total : (⨆ i, value i) = ⊤
  unique : ∀ p i j, (value i).atCond p → (value j).atCond p → i = j

namespace ChosenOrder
variable {I : Type} {S : I → Type} [∀ i, Preorder (S i)]

def combine (π : ∀ i, Projection (S i) P) : Projection (ChosenOrder S) P where
  proj x := (π x.idx).proj x.cond
  mono := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨e,h⟩
    change i = j at e
    subst j
    exact (π i).mono h
  lift := by
    rintro ⟨i,x⟩ p h
    obtain ⟨y,l,k⟩ := (π i).lift x p h
    exact ⟨⟨i,y⟩,same.mpr l,k⟩

theorem quotient (π : ∀ i, Projection (S i) P) (name : ChoiceName P I)
    (fixed : ∀ i x, (name.value i).atCond ((π i).proj x))
    (rel : ∀ i, (π i).QuotientCC ℵ₁) : (combine π).QuotientCC ℵ₁ := by
  intro p H active bad
  have e : (⨆ i, name.value i).atCond p := by rw [name.total]; trivial
  obtain ⟨q,l,i,h⟩ := (some_at ..).mp e p le_rfl
  obtain ⟨r,k,a,b⟩ := rel i q (fun j x => H j (mk i x))
    (fun _ d j x => active _ (d.trans l) j (mk i x))
    (fun _ d j t n x y hx hy z zx zy =>
      bad _ (d.trans l) j t n (mk i x) (mk i y) hx hy (mk i z) (same.mpr zx) (same.mpr zy))
  refine ⟨r,k.trans l,a,?_⟩
  rintro s u j ⟨t,x⟩ m
  obtain ⟨v,f,g⟩ := active s (u.trans (k.trans l)) j _ m s le_rfl
  have eq := name.unique v i t (Value.down _ (f.trans (u.trans k)) h)
    (Value.down _ g (fixed t x))
  subst t
  exact b s u j x m

end ChosenOrder

end Continuum.Iteration.Prescribe
end
