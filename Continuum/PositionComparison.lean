import Continuum.PositionValues

/-! # Comparison of order types through an inclusion of named images -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}

open Set
variable {a : I} {b : J}


open FiniteHeight.Values (Jech615 RealizesRelation FoundedAt ExtensionalAt downSequence)
variable {E : Index κ → I → Value P} {u v w : Index κ}

variable [Nonempty P] [LinearOrder I] {g : Iio u → Obj P} {α β : Ordinal.{0}}


variable [LinearOrder J] {F : Index κ → J → Value P} {h : Iio u → Obj P}
    {δ γ : Ordinal.{0}} {x : I} {y : J} {f : I → J}

def Included (E : Index κ → I → Value P) (F : Index κ → J → Value P) (f : I → J)
    (u : Index κ) (p : P) :=
  ∀ x q, q ≤ p → (imageBefore E u x).atCond q → (imageBefore F u (f x)).atCond q

omit [Nonempty P] [LinearOrder I] [LinearOrder J] in
theorem Included.down (sub : Included E F f u p) (l : q ≤ p) : Included E F f u q :=
  fun x r d => sub x r (d.trans l)


theorem located_le (e : ∀ p, BijAt p E) (d : ∀ p, BijAt p F) (inc : StrictMono f)
    (r : RealizesRelation p (induced E u) g) (s : RealizesRelation p (induced F u) h)
    (a : (family g =ᴮ ground P α).atCond p) (b : (family h =ᴮ ground P β).atCond p)
    (sub : Included E F f u p) (l : q ≤ p) (m : Located E g q x δ) (n : Located F h q (f x) γ) :
    δ ≤ γ := by
  induction γ using (wellFounded_lt (α := Ordinal.{0})).induction generalizing q x δ with
  | h γ ih =>
    by_contra! bad
    have da : δ < α := by
      obtain ⟨i,_,v⟩ := m
      exact lt_of_mem (mem_subst v (Value.down _ l a) (family_entry g i q))
    obtain ⟨t,k,y,z⟩ := locate_at e (Value.down _ l a) (bad.trans da)
    have yx := (located_lt e (r.mono (k.trans l)) z (m.down k)).mpr bad
    obtain ⟨v,w,η,_,o⟩ := locate_element (Value.down _ (k.trans l) b) (sub _ t (k.trans l) z.mem)
    have vq := w.trans k
    have lt := (located_lt d (s.mono (vq.trans l)) o (n.down vq)).mp (inc yx)
    exact lt.not_ge (ih η lt (vq.trans l) (z.down w) o)

theorem HasType.le (e : ∀ p, BijAt p E) (d : ∀ p, BijAt p F) (inc : StrictMono f)
    (sub : Included E F f u p) (a : HasType E u α p) (b : HasType F u β p) :
    α ≤ β := by
  obtain ⟨g,r,a⟩ := a
  obtain ⟨h,s,b⟩ := b
  by_contra! lt
  obtain ⟨q,l,x,m⟩ := locate_at e a lt
  obtain ⟨t,k,γ,v,n⟩ := locate_element (Value.down _ l b) (sub _ q l m.mem)
  exact v.not_ge (located_le e d inc r s a b sub (k.trans l) (m.down k) n)

theorem HasType.lt (e : ∀ p, BijAt p E) (d : ∀ p, BijAt p F) (inc : StrictMono f)
    (sub : Included E F f u p) (top : ∀ x, f x < y) (m : (imageBefore F u y).atCond p)
    (a : HasType E u α p) (b : HasType F u β p) : α < β := by
  obtain ⟨g,r,a⟩ := a
  obtain ⟨h,s,b⟩ := b
  obtain ⟨q,l,δ,t,v⟩ := locate_element b m
  suffices α ≤ δ from this.trans_lt t
  by_contra! lt
  obtain ⟨r',k,x,w⟩ := locate_at e (Value.down _ l a) lt
  have rp := k.trans l
  obtain ⟨o,c,γ,_,n⟩ := locate_element (Value.down _ rp b) (sub _ _ rp w.mem)
  have z := (located_lt d (s.mono (c.trans rp)) n (v.down (c.trans k))).mp (top x)
  exact z.not_ge (located_le e d inc r s a b sub (c.trans rp) (w.down c) n)

end Continuum.Preparation.Batch
end
