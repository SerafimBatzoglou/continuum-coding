module

public import Continuum.TableChain

/-! # Ordinal rank of tuples ordered by maximum, then lexicographically -/

@[expose] public section
namespace Continuum.Packing
open Cardinal Ordinal Set

/-- The lexicographic comparison and maximum of a nonempty block of coordinates.
Only the outermost block gets ranked. -/
structure Block (ρ : Cardinal.{0}) (X : Type) where
  inf : ℵ₀ ≤ ρ
  lex : X → X → Prop
  well : IsWellOrder X lex
  peak : X → Index ρ
  small : ∀ a, #{x // peak x ≤ a} < ρ

variable {ρ η : Cardinal.{0}} {X Y : Type}

def coord (h : ℵ₀ ≤ ρ) : Block ρ (Index ρ) where
  inf := h
  lex := (· < ·)
  well := inferInstance
  peak := id
  small a := by
    change #(Iic a) < ρ
    rw [← Iio_union_right]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt h (Index.small _)
      (by rw [mk_singleton]; exact one_lt_aleph0.trans_le h))

namespace Block

noncomputable def pair (A : Block ρ X) (B : Block ρ Y) : Block ρ (X × Y) where
  inf := A.inf
  lex := Prod.Lex A.lex B.lex
  well := by
    let _ := A.well
    let _ := B.well
    infer_instance
  peak x := max (A.peak x.1) (B.peak x.2)
  small a := by
    let f : {x : X × Y // max (A.peak x.1) (B.peak x.2) ≤ a} →
        {x // A.peak x ≤ a} × {y // B.peak y ≤ a} := fun z =>
      (⟨z.val.1,(max_le_iff.mp z.property).1⟩,⟨z.val.2,(max_le_iff.mp z.property).2⟩)
    have inj : Function.Injective f := by
      intro x y eq
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.val) eq)
        (congrArg (fun p => p.2.val) eq))
    apply (mk_le_of_injective inj).trans_lt
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact mul_lt_of_lt A.inf (A.small a) (B.small a)

variable (A : Block ρ X)

def earlier (x y : X) : Prop :=
  Prod.Lex (· < ·) A.lex (A.peak x,x) (A.peak y,y)

theorem earlier_iff (x y : X) :
    A.earlier x y ↔ A.peak x < A.peak y ∨ A.peak x = A.peak y ∧ A.lex x y :=
  Prod.lex_def

instance : IsWellOrder X A.earlier := by
  let _ := A.well
  let f : X ↪ Index ρ × X := ⟨fun x => (A.peak x,x), fun _ _ h => congrArg Prod.snd h⟩
  exact (RelEmbedding.preimage f (Prod.Lex (· < ·) A.lex)).isWellOrder

theorem rank_lt (x : X) : typein A.earlier x < ρ.ord := by
  rw [Cardinal.lt_ord,card_typein]
  have sub : {y | A.earlier y x} ⊆ {y | A.peak y ≤ A.peak x} := by
    intro y h
    exact ((A.earlier_iff _ _).mp h).elim LT.lt.le (fun e => e.1.le)
  exact (mk_le_mk_of_subset sub).trans_lt (A.small (A.peak x))

/-- π, ranked over the full product, including tuples outside any restricted input sorts. -/
noncomputable def rank : X ↪ Index ρ where
  toFun x := Index.ofOrd _ (A.rank_lt x)
  inj' := by
    intro x y h
    apply typein_injective A.earlier
    simpa using congrArg Index.rank h

@[simp] theorem rank_eq (x : X) : Index.rank (A.rank x) = typein A.earlier x :=
  Index.rank_ofOrd (A.rank_lt x)

theorem predecessor_bounded {x y : X} (h : A.earlier y x) : A.peak y ≤ A.peak x :=
  ((A.earlier_iff _ _).mp h).elim LT.lt.le (fun e => e.1.le)

/-- An order isomorphism on the predecessor set certifies precisely the rank. -/
theorem rank_certificate (x : X) (o : Ordinal.{0}) :
    Index.rank (A.rank x) = o ↔
      Nonempty (Subrel A.earlier (fun y => A.earlier y x) ≃r
        (LT.lt : o.ToType → o.ToType → Prop)) := by
  rw [rank_eq,← type_eq]
  change _ ↔ typein A.earlier x = typeLT o.ToType
  rw [type_toType]

end Block

noncomputable def lift (h : ρ ≤ η) : Index ρ ↪ Index η where
  toFun i := Index.ofOrd _ ((Index.rank_lt i).trans_le (ord_strictMono.monotone h))
  inj' := by
    intro x y e
    apply Index.rank_inj
    simpa using congrArg Index.rank e

@[simp] theorem lift_eq (h : ρ ≤ η) (i : Index ρ) :
    Index.rank (lift h i) = Index.rank i := by simp [lift]

noncomputable def nat (h : ℵ₀ ≤ ρ) : ℕ ↪ Index ρ where
  toFun i := Index.ofOrd i ((natCast_lt_omega0 i).trans_le
    (ord_aleph0.symm.le.trans (ord_strictMono.monotone h)))
  inj' := by
    intro x y e
    apply Nat.cast_injective (R := Ordinal.{0})
    simpa only [Index.rank_ofOrd] using congrArg Index.rank e

noncomputable def bit (h : ℵ₀ ≤ ρ) : Bool ↪ Index ρ :=
  (⟨Bool.toNat,by decide⟩ : Bool ↪ ℕ).trans (nat h)

noncomputable def three (h : ℵ₀ ≤ ρ) : Fin 3 ↪ Index ρ :=
  (⟨Fin.val,Fin.val_injective⟩ : Fin 3 ↪ ℕ).trans (nat h)

theorem shift_lt (h : ℵ₀ ≤ ρ) (e : η = Order.succ ρ) (x : Index η) :
    ρ.ord + Index.rank x < η.ord := by
  subst η
  rw [Cardinal.lt_ord,card_add,card_ord,Order.lt_succ_iff]
  exact (add_le_add le_rfl (Order.lt_succ_iff.mp (Cardinal.lt_ord.mp
    (Index.rank_lt x)))).trans_eq (add_eq_self h)

/-- Ordinal left addition sends every index below ρ⁺ into the address range. -/
noncomputable def shift (h : ℵ₀ ≤ ρ) (e : η = Order.succ ρ) :
    Index η ↪ Table.Address ρ where
  toFun x := ⟨Index.ofOrd _ ((shift_lt h e x).trans_eq (congrArg Cardinal.ord e)),
    by rw [Index.rank_ofOrd]; exact le_self_add⟩
  inj' := by
    intro x y he
    apply Index.rank_inj
    apply add_left_cancel (a := ρ.ord)
    simpa using congrArg (fun a : Table.Address ρ => Index.rank a.val) he

@[simp] theorem shift_eq (h : ℵ₀ ≤ ρ) (e : η = Order.succ ρ) (x : Index η) :
    Index.rank (shift h e x).val = ρ.ord + Index.rank x := by simp [shift]

/-- Check addition by a tagged ordered sum. -/
theorem shift_certificate (h : ℵ₀ ≤ ρ) (e : η = Order.succ ρ) (x : Index η)
    (o : Ordinal.{0}) :
    Index.rank (shift h e x).val = o ↔
      Nonempty (Sum.Lex (LT.lt : Index ρ → Index ρ → Prop)
        (LT.lt : (Index.rank x).ToType → (Index.rank x).ToType → Prop) ≃r
          (LT.lt : o.ToType → o.ToType → Prop)) := by
  rw [shift_eq,← type_eq]
  change _ ↔ typeLT ρ.ord.ToType + typeLT (Index.rank x).ToType = typeLT o.ToType
  rw [type_toType,type_toType,type_toType]

end Continuum.Packing
