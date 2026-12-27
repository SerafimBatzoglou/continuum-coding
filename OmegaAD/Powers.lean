import OmegaAD.SetSemantics

noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Model
open Continuum SmallName SmallName.Internal Value Logic Forcing Cardinal Preparation
open Moore.Common (powerSetSize)
variable {P : Type} [Preorder P] [Nonempty P] {μ κ : Cardinal.{0}}

theorem exact_power (up : Enumerates P μ κ) (F : Index κ → Index μ → Value P)
    (apart : ∀ i j p, (∀ n q, q ≤ p → ((F i n).atCond q ↔ (F j n).atCond q)) → i = j) :
    powerSetSize P μ κ = ⊤ := by
  refine inf_eq_top_iff.mpr ⟨compare_upper up,?_⟩
  let A := Coordinates.ord P μ.ord
  let B i := A.write (F i)
  have mem (i n) : (A.point n ∈ᴮ B i) = F i n := congrFun (A.trace_write (F i)) n
  rw [slots,slots]
  apply compare_lower _ _ B (fun i => A.power (F i))
  intro i j p h
  apply apart i j p
  intro n q l
  rw [← mem,← mem]
  exact ⟨mem_subst (eq_refl _ _) (Value.down _ l h),
    mem_subst (eq_refl _ _) (Value.down _ l (eq_flip h))⟩

theorem old_power (up : Enumerates P μ κ) (low : κ ≤ 2 ^ μ) : powerSetSize P μ κ = ⊤ := by
  obtain ⟨e⟩ : Nonempty (Index κ ↪ Set (Index μ)) := (le_def _ _).mp (by
    rw [mk_set,mk_ord_toType,mk_ord_toType]; exact low)
  apply exact_power up (fun i j => Value.const P (j ∈ e i))
  exact fun _ _ p t => e.injective (Set.ext fun n => t n p le_rfl)

theorem new_reals (up : Enumerates P ℵ₀ Forcing.Lambda) (low : FS.ManyReals P) :
    powerSetSize P ℵ₀ Forcing.Lambda = ⊤ := by
  obtain ⟨F,w⟩ := low
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Index ℵ₀) :=
    Cardinal.eq.mp (mk_nat.trans (mk_ord_toType _).symm)
  apply exact_power up (fun i n => F i (e.symm n))
  intro i j p t
  by_contra ne
  have g : (⨅ n, bi (F i n) (F j n)).atCond p := by
    refine (all_at ..).mpr fun n => bi_at.mpr ?_
    simpa using t (e n)
  rw [w _ _ ne] at g
  exact g

structure Both (P : Type) [Preorder P] [Nonempty P] : Prop where
  continuum : powerSetSize P ℵ₀ Forcing.Lambda = ⊤
  higher : powerSetSize P ℵ₁ Forcing.Lambda = ⊤
  semantic : Semantics P

theorem both {e : Table} {C : Bits} {S : FS.Rules} (h : FS.Output e C S) :
    Both (FS.Final S) := ⟨new_reals h.realUpper h.realLower,
      old_power h.power le_rfl,semantics h.families⟩

end OmegaAD.Model
