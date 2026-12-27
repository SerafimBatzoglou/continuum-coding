import SingularPrepareCombine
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

theorem oldOnto (sm : β.card ≤ ν) (pos : 0 < β) (p : P) : onto ν.ord β p := by
  have : Nonempty β.ToType := ⟨Ordinal.ToType.mk ⟨0,pos⟩⟩
  obtain ⟨e⟩ : Nonempty (β.ToType ↪ Ix ν) :=
    (Cardinal.le_def _ _).mp ((mk_toType _).le.trans (sm.trans_eq (mk_ord_toType _).symm))
  exact old (Function.invFun e) (fun y => ⟨e y,(Function.leftInverse_invFun e.injective y).symm⟩) p

theorem shrink (h : onto α β p) {γ : Ordinal.{0}} (sm : γ.card ≤ β.card) (pos : 0 < γ) :
    onto α γ p := by
  have : Nonempty γ.ToType := ⟨Ordinal.ToType.mk ⟨0,pos⟩⟩
  obtain ⟨e⟩ : Nonempty (γ.ToType ↪ β.ToType) :=
    (Cardinal.le_def _ _).mp ((mk_toType _).le.trans (sm.trans_eq (mk_toType _).symm))
  obtain ⟨f,fn,hit⟩ := h
  refine ⟨_,SingularProduct.push_fn fn (Function.invFun e),?_⟩
  intro j q l
  obtain ⟨r,k,i,y,u,rfl⟩ := hit (e j) q l
  exact ⟨r,k,i,_,SingularProduct.push_le _ _ _ _ r u,(Function.leftInverse_invFun e.injective j).symm⟩

structure Next (ν μ : Cardinal.{0}) (p : P) : Prop where
  lt : ν < μ
  lower : ∀ β : Ordinal.{0}, 0 < β → β < μ.ord → onto ν.ord β p
  stop : ∀ q ≤ p, ¬onto ν.ord μ.ord q

theorem Next.down (h : Next ν μ p) (l : q ≤ p) : Next ν μ q :=
  ⟨h.lt,fun β a b => weaken l (h.lower β a b),fun t d => h.stop t (d.trans l)⟩

theorem decideNext (inf : ℵ₀ ≤ ν) (p : P) : ∃ q ≤ p, ∃ μ, Next ν μ q := by
  let S := {a : Cardinal.{0} | ν < a ∧ ∃ q ≤ p, ∀ r ≤ q, ¬onto ν.ord a.ord r}
  let b := max #P ν
  have big : ℵ₀ ≤ b := inf.trans (le_max_right _ _)
  have up : ν < Order.succ b := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have non : S.Nonempty := by
    have reg : RegularIn (Order.succ b) P := SingularProduct.larger
      ⟨isRegular_succ big,big.trans_lt (Order.lt_succ _)⟩
      ((le_max_left _ _).trans_lt (Order.lt_succ _))
    exact ⟨_,up,p,le_rfl,fun _ _ => First.noOnto reg (ord_lt_ord.mpr up)⟩
  let μ := wellFounded_lt.min S non
  obtain ⟨l,q,j,k⟩ : μ ∈ S := wellFounded_lt.min_mem S non
  refine ⟨q,j,μ,l,?_,k⟩
  intro β a t
  rcases le_or_gt β.card ν with d|d
  · exact oldOnto d a p |> weaken j
  apply combine
  intro r e
  by_contra! bad
  have m : β.card ∈ S := ⟨d,r,e.trans j,fun u w h =>
    bad u w (shrink h (card_ord _).ge a)⟩
  exact wellFounded_lt.not_lt_min S m (show β.card < μ from lt_ord.mp t)

end Singular.Wide.Prepare
end
