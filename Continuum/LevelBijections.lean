module

public import Continuum.TreeChoices

/-! # Obtaining enumerations from countability in the product extension

For an infinite level the assertion of size ℵ₀ allows a different graph
on each cone. We assemble one numbering in the product, before knowing
which of the two sides will be chosen by the prefix.
-/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Cardinal Value FiniteHeight
open FiniteHeight.Tower.Eval (Bits Proper bits proper Truth.tree)
open BooleanTest.Truth (join)

variable {P : Type} [Preorder P]

structure BijectionAt (Z : Tower.Eval.Bits 1 P) (i : Label) (p : P) (e : ℕ → Label → Value P) : Prop where
  total : ∀ n, (⨆ x, e n x).atCond p
  valid : ∀ q ≤ p, ∀ n x, (e n x).atCond q → (Z 2 x i).atCond q
  bij : ∀ q ≤ p, ∀ n m x y, (e n x).atCond q → (e m y).atCond q → (n = m ↔ x = y)
  covers : ∀ q ≤ p, ∀ x, (Z 2 x i).atCond q → (⨆ n, e n x).atCond q

structure TreeInput (P : Type) [Preorder P] where
  Z : Tower.Eval.Bits 1 P
  proper : ∀ p, Proper Z p
  above : ∀ p i j x, i < j → (Z 2 x i).atCond p →
    (⨆ y, Z 2 y j ⊓ Z 1 x y).atCond p
  count : ∀ i, height firstLevel ≤ i → ∀ p : P, ∃ q ≤ p, ∃ e, BijectionAt Z i q e

namespace TreeInput
variable (T : TreeInput P)

theorem enumerate (i : Label) (hi : height firstLevel ≤ i) :
    ∃ e, ∀ p : P, BijectionAt T.Z i p e := by
  let U := {q : P | ∃ e, BijectionAt T.Z i q e}
  obtain ⟨s,sub,anti,meet⟩ := antichain U
  choose f hf using fun a : s => sub a.property
  let e (n : ℕ) (x : Label) := ⨆ a : s, cone a.val ⊓ f a n x
  have dense (p : P) : ∃ q ≤ p, ∃ a : s, q ≤ a.val := by
    obtain ⟨q,l,h⟩ := T.count i hi p
    obtain ⟨a,hA,r,k,v⟩ := meet q h
    exact ⟨r,k.trans l,⟨a,hA⟩,v⟩
  have eq (a : s) (q : P) (l : q ≤ a.val) (n x) :
      (e n x).atCond q ↔ (f a n x).atCond q := by
    unfold e
    rw [exists_at]
    constructor
    · intro h
      apply Value.regular
      intro r k
      obtain ⟨v,d,b,u,w⟩ := h r k
      have same : a = b := Subtype.ext (by_contra fun ne =>
        anti a.property b.property ne ⟨v,d.trans (k.trans l),u⟩)
      exact ⟨v,d,same.symm ▸ w⟩
    · exact fun h r k => ⟨r,le_rfl,a,k.trans l,Value.down _ k h⟩
  refine ⟨e,fun p => ⟨?_,?_,?_,?_⟩⟩
  · intro n
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,l,a,k⟩ := dense q
    obtain ⟨v,d,x,h⟩ := (some_at ..).mp ((hf a).total n) r k
    exact ⟨v,d.trans l,x,(eq a v (d.trans k) n x).mpr h⟩
  · intro q _ n x h
    apply Value.regular
    intro r l
    obtain ⟨v,d,a,k⟩ := dense r
    exact ⟨v,d,(hf a).valid v k n x ((eq a v k n x).mp (Value.down _ (d.trans l) h))⟩
  · intro q _ n m x y h g
    obtain ⟨v,d,a,k⟩ := dense q
    exact (hf a).bij v k n m x y ((eq a v k n x).mp (Value.down _ d h))
      ((eq a v k m y).mp (Value.down _ d g))
  · intro q _ x h
    apply (some_at ..).mpr
    intro r l
    obtain ⟨v,d,a,k⟩ := dense r
    obtain ⟨u,b,n,g⟩ := (some_at ..).mp
      ((hf a).covers v k x (Value.down _ (d.trans l) h)) v le_rfl
    exact ⟨u,b.trans d,n,(eq a u (b.trans k) n x).mpr g⟩

def names (i : Label) : ℕ → Label → Value P :=
  if h : height firstLevel ≤ i then (T.enumerate i h).choose else fun _ _ => ⊥

theorem names_at (i : Label) (h : height firstLevel ≤ i) (p : P) :
    BijectionAt T.Z i p (T.names i) := by
  rw [names,dite_eq_left h]
  exact (T.enumerate i h).choose_spec p

def number : NumberedName P where
  Z := T.Z
  proper := T.proper
  above := T.above
  num := T.names
  total p i n h := (T.names_at i h p).total n
  valid p i n x u := by
    by_cases h : height firstLevel ≤ i
    · exact (T.names_at i h p).valid p le_rfl n x u
    · rw [names,dite_eq_right h] at u; exact False.elim u
  bij p i n m x y u v := by
    by_cases h : height firstLevel ≤ i
    · exact (T.names_at i h p).bij p le_rfl n m x y u v
    · rw [names,dite_eq_right h] at u; exact False.elim u
  covers p i x h u := (T.names_at i h p).covers p le_rfl x u

end TreeInput

namespace TreeInput

theorem unit_iff (T : Tower.Tree 1) :
    (∃ N : TreeInput Unit, N.Z = Tower.Eval.bits T) ↔
      T.Normal ∧ ∀ i, height firstLevel ≤ i → #(T.level i) = ℵ₀ := by
  have level (x i) : (Tower.Eval.bits (P := Unit) T 2 x i).atCond () ↔
      x ∈ T.level i := T.bit_two _ _
  have pred (x y) : (Tower.Eval.bits (P := Unit) T 1 x y).atCond () ↔
      T.pred x y := T.bit_one _ _
  constructor
  · rintro ⟨N,eq⟩
    have above := N.above
    have count := N.count
    rw [eq] at above count
    constructor
    · intro x i lt
      obtain ⟨y,h,k⟩ := (join _).mp (above () _ _ _ lt ((level ..).mpr x.mem))
      exact ⟨⟨y,i,(level ..).mp h⟩,Or.inr ((pred ..).mp k),rfl⟩
    · intro i hi
      obtain ⟨_,_,f,h⟩ := count i hi ()
      choose x hx using fun n => (join _).mp (h.total n)
      let e : ℕ → T.level i := fun n => ⟨x n,(level ..).mp (h.valid () le_rfl _ _ (hx n))⟩
      have inj : Function.Injective e := fun a b he =>
        (h.bij () le_rfl _ _ _ _ (hx a) (hx b)).mpr (congrArg Subtype.val he)
      have onto : Function.Surjective e := by
        intro y
        obtain ⟨n,u⟩ := (join _).mp (h.covers () le_rfl y.val ((level ..).mpr y.property))
        exact ⟨n,Subtype.ext ((h.bij () le_rfl _ _ _ _ (hx n) u).mp rfl)⟩
      exact (Cardinal.mk_congr (Equiv.ofBijective e ⟨inj,onto⟩)).symm.trans mk_nat
  · rintro ⟨normal,width⟩
    refine ⟨⟨Tower.Eval.bits T,Tower.Eval.proper T,?_,?_⟩,rfl⟩
    · intro p i j x lt h
      let a : T.Node := ⟨x,i,(level ..).mp h⟩
      obtain ⟨b,u,rfl⟩ := normal a j lt
      apply (join _).mpr
      refine ⟨b.val,(level ..).mpr b.mem,(pred ..).mpr ?_⟩
      rcases u with e|m
      · exact (lt.ne (congrArg LevelTree.Node.height e.symm)).elim
      · exact m
    · intro i hi p
      obtain ⟨e⟩ := (Cardinal.eq.mp ((mk_nat).trans (width i hi).symm))
      let f (n : ℕ) (x : Label) := Value.const Unit ((e n).val = x)
      refine ⟨p,le_rfl,f,fun n => (join _).mpr ⟨_,rfl⟩,?_,?_,?_⟩
      · intro q _ n x hx
        exact (level ..).mpr ((show (e n).val = x from hx) ▸ (e n).property)
      · intro q _ n m x y hx hy
        rw [← show (e n).val = x from hx,← show (e m).val = y from hy]
        exact ⟨fun h => h ▸ rfl,fun h => e.injective (Subtype.ext h)⟩
      · intro q _ x h
        obtain ⟨n,hn⟩ := e.surjective ⟨x,(level ..).mp h⟩
        exact (join _).mpr ⟨n,congrArg Subtype.val hn⟩

end TreeInput


end Continuum.Iteration
end
