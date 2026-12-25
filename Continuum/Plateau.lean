module

public import Continuum.ListSyntax

/-! # Cardinal arithmetic of the unified enumeration -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language Cardinal Ordinal

variable {m : ℕ}

noncomputable def top (m : ℕ) := trueAt m (Fin.last m)

theorem top_card (m : ℕ) : (top m).val.card = base m := true_card _

theorem zero_card (m : ℕ) : (zeroHeight m).val.card = ℵ₀ := by
  rw [zero_val]
  exact Hereditary.card_O

theorem fresh_iff (a : V m) :
    (∀ Y, ∃ x, Checks.Subset mem x a ∧ ¬ mem x Y) ↔
    base (m+1) ≤ 2 ^ a.val.card := by
  rw [← succ,Order.succ_le_iff,← ZFSet.card_powerset]
  constructor
  · intro fresh
    by_contra! le
    have h : In m a.val.powerset :=
      ZFSet.hereditarily_iff.mpr ⟨le,fun _ hx => sub (ZFSet.mem_powerset.mp hx) a.property⟩
    obtain ⟨x,hx,no⟩ := fresh ⟨_,h⟩
    exact no (ZFSet.mem_powerset.mpr ((subset_iff _ _).mp hx))
  · intro lt Y
    by_contra! all
    have incl : a.val.powerset ⊆ Y.val := by
      intro x hx
      have h := ZFSet.mem_powerset.mp hx
      exact all ⟨x,sub h a.property⟩ ((subset_iff _ _).mpr h)
    exact lt.not_ge ((ZFSet.card_mono incl).trans (small Y))

abbrev Subsets (a : V m) := {x // Checks.Subset mem x a}
abbrev Ords (m : ℕ) := {i : V m // Checks.Ord mem i}
abbrev Index (m : ℕ) := (base (m+1)).ord.ToType

noncomputable def subsets (a : V m) : Height.Idx a.val.powerset ≃ Subsets a :=
  (Height.enum _).trans {
    toFun x :=
      ⟨⟨x.val,sub (ZFSet.mem_powerset.mp x.property) a.property⟩,
        (subset_iff _ _).mpr (ZFSet.mem_powerset.mp x.property)⟩
    invFun x := ⟨x.val.val,ZFSet.mem_powerset.mpr ((subset_iff _ _).mp x.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem size_ord (x : Ords m) : x.val.val.rank < (base (m+1)).ord := by
  have h := (ordinal_iff _).mp x.property
  rw [lt_ord, ← succ,Order.lt_succ_iff,← card_toZFSet,h.toZFSet_rank_eq]
  exact small _

noncomputable def ordinalIndex (m) : Ords m ≃ Index m := by
  let f := (LT.lt : Index m → Index m → Prop)
  have bound (x : Ords m) : x.val.val.rank < Ordinal.type f := by
    change x.val.val.rank < typeLT (base (m+1)).ord.ToType
    rw [type_toType]
    exact size_ord x
  let g := fun x => Ordinal.enum f ⟨_,bound x⟩
  apply Equiv.ofBijective g
  constructor
  · intro x y h
    have eq := congrArg Subtype.val ((Ordinal.enum f).injective h)
    exact Subtype.ext (Subtype.ext ((((ordinal_iff _).mp x.property).rank_inj
      ((ordinal_iff _).mp y.property)).mp eq))
  · intro i
    let t := (Ordinal.enum f).symm i
    have le : t.val.card ≤ base m := by
      have h := t.property
      change t.val < typeLT (base (m+1)).ord.ToType at h
      have lt := lt_of_lt_of_eq h (type_toType _)
      have e := lt_ord.mp lt
      exact Order.lt_succ_iff.mp (lt_of_lt_of_eq e (succ m).symm)
    let x : Ords m := ⟨ord t.val le,ord_valid (s := le)⟩
    refine ⟨x,?_⟩
    apply (Ordinal.enum f).symm.injective
    unfold g
    rw [RelIso.symm_apply_apply]
    exact Subtype.ext (Ordinal.rank_toZFSet t.val)

theorem top_bound (u : Subsets (top m) ↪ Ords m) :
    2 ^ base m ≤ base (m+1) := by
  let f := (subsets (top m)).toEmbedding.trans (u.trans (ordinalIndex m).toEmbedding)
  have h := mk_le_of_injective f.injective
  change (top m).val.powerset.card ≤ #(base (m+1)).ord.ToType at h
  rwa [ZFSet.card_powerset,top_card,mk_ord_toType] at h

/-- Repetitions of outputs are harmless. Coverage and single-valuedness
already give the upper bound. -/
theorem via_graph (G : V m → V m → Prop)
    (covers : ∀ x, Checks.Subset mem x (top m) → ∃ b, Checks.Ord mem b ∧ G b x)
    (unique : ∀ b x y, G b x → G b y → x = y) : 2 ^ base m ≤ base (m+1) := by
  choose f h g using fun x : Subsets (top m) => covers _ x.property
  apply top_bound
  refine ⟨fun x => ⟨f x,h x⟩,?_⟩
  intro x y eq
  have e : f x = f y := congrArg Subtype.val eq
  exact Subtype.ext (unique _ _ _ (g x) (by rw [e]; exact g y))

theorem plateau (fresh : ∀ Y, ∃ x, Checks.Subset mem x (zeroHeight m) ∧ ¬ mem x Y)
    (upper : 2 ^ base m ≤ base (m+1)) (i : ℕ) (hi : i < m+1) :
    2 ^ base i = base (m+1) := by
  have lower := (fresh_iff _).mp fresh
  rw [zero_card] at lower
  exact le_antisymm ((power_le_power_left two_ne_zero (mono (Nat.le_of_lt_succ hi))).trans upper)
    (lower.trans (power_le_power_left two_ne_zero (aleph0_le_aleph _)))

end Continuum.FiniteHeight
