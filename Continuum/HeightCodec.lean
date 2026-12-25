module

public import Continuum.HigherContext
public import Continuum.Packing

/-! # Quantifying over small sets and relations via sets of ordered pairs in V height -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language Cardinal
variable {height : ℕ}

noncomputable def nat (n : ℕ) : V height :=
  ord (n : Ordinal.{0}) ((Ordinal.card_le_card (Ordinal.natCast_lt_omega0 n).le).trans
    (Ordinal.card_omega0.le.trans (aleph0_le_aleph _)))

theorem nat_inj : Function.Injective (nat (height := height)) := by
  intro i j eq
  exact Nat.cast_injective (R := Ordinal.{0})
    (Ordinal.toZFSet_injective (congrArg Subtype.val eq))

theorem nat_mem (n : ℕ) : mem (nat n) (zeroHeight height) := by
  change (n : Ordinal.{0}).toZFSet ∈ (zeroHeight height).val
  rw [zero_val]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 _)

theorem mem_O {x : V height} (h : mem x (zeroHeight height)) : ∃ n, nat n = x := by
  change x.val ∈ (zeroHeight height).val at h
  rw [zero_val] at h
  obtain ⟨b,lt,e⟩ := Ordinal.mem_toZFSet_iff.mp h
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp lt
  exact ⟨n,Subtype.ext e⟩

structure Codec (height : ℕ) (X : Type) where
  val : X → V height
  inj : Function.Injective val
  small : #X ≤ base height

namespace Codec
variable {X Y : Type} (a : Codec height X) (b : Codec height Y)

def view (s : V height) : Set X := {x | mem (a.val x) s}

theorem view_onto : Function.Surjective a.view := by
  intro t
  obtain ⟨s,h⟩ := collect (fun x : t => a.val x.val)
    ((mk_subtype_le _).trans a.small)
  refine ⟨s,Set.ext fun x => (h (a.val x)).trans ?_⟩
  constructor
  · rintro ⟨y,e⟩
    exact a.inj e ▸ y.property
  · exact fun hx => ⟨⟨x,hx⟩,rfl⟩

noncomputable def prod : Codec height (X × Y) where
  val z := pair (a.val z.1) (b.val z.2)
  inj := fun _ _ h => Prod.ext (a.inj (pair_inj h).1) (b.inj (pair_inj h).2)
  small := by
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' a.small b.small).trans_eq (mul_eq_self (aleph0_le_aleph _))

def relation (s : V height) (x : X) (y : Y) : Prop := Checks.Link mem s (a.val x) (b.val y)

theorem relation_iff (s : V height) (x : X) (y : Y) :
    a.relation b s x y ↔ (x,y) ∈ (a.prod b).view s := by
  constructor
  · rintro ⟨p,hp,pp⟩
    change mem (pair _ _) s
    rwa [← pair_eq pp]
  · exact fun h => ⟨_,h,pair_valid _ _⟩

theorem relation_onto : Function.Surjective (a.relation b) := by
  intro R
  obtain ⟨s,h⟩ := (a.prod b).view_onto {z | R z.1 z.2}
  refine ⟨s,?_⟩
  funext x y
  apply propext
  rw [relation_iff,h]
  rfl

universe u
variable {Γ : Type u} {C : Context height Γ}

def someSet (p : Γ → Set X → Prop)
    (f : (C.bind id).Code (fun z => p z.1 (a.view z.2))) :
    C.Code (fun γ => ∃ t, p γ t) :=
  Context.cover a.view a.view_onto f

def someRelation (p : Γ → (X → Y → Prop) → Prop)
    (f : (C.bind id).Code (fun z => p z.1 (a.relation b z.2))) :
    C.Code (fun γ => ∃ R, p γ R) :=
  Context.cover (a.relation b) (a.relation_onto b) f

variable {ρ : Cardinal.{0}} (h : ρ ≤ base height)

noncomputable def ordinal : Codec height (Continuum.Index ρ) where
  val i := ord (Continuum.Index.rank i) ((lt_ord.mp (Continuum.Index.rank_lt i)).le.trans h)
  inj := by
    intro i j eq
    exact Continuum.Index.rank_inj (Ordinal.toZFSet_injective (congrArg Subtype.val eq))
  small := (mk_ord_toType _).le.trans h

@[simp] theorem ordinal_mem (i j : Continuum.Index ρ) :
    mem ((ordinal h).val i) ((ordinal h).val j) ↔ i < j :=
  by simp only [ordinal,mem_ord,Continuum.Index.rank_lt_rank]

noncomputable def carrier := ord ρ.ord ((card_ord _).le.trans h)

theorem member (x : V height) :
    mem x (carrier h) ↔ ∃ i, (ordinal h).val i = x := by
  constructor
  · intro hx
    obtain ⟨o,lt,rfl⟩ := member_ord hx
    refine ⟨Continuum.Index.ofOrd o lt,Subtype.ext ?_⟩
    exact congrArg Ordinal.toZFSet (Continuum.Index.rank_ofOrd lt)
  · rintro ⟨i,rfl⟩
    simpa only [ordinal,carrier,mem_ord] using Continuum.Index.rank_lt i

noncomputable def domain (c : C.Ref (fun _ => carrier h)) : C.Domain (ordinal h).val :=
  ⟨_,c,member h⟩

noncomputable def natural : Codec height ℕ :=
  ⟨nat,nat_inj,mk_nat.le.trans (aleph0_le_aleph _)⟩

noncomputable def naturals (c : C.Ref (fun _ => zeroHeight height)) : C.Domain (natural (height := height)).val :=
  ⟨zeroHeight height,c,fun _ => ⟨mem_O,by rintro ⟨n,rfl⟩; exact nat_mem n⟩⟩

end Codec
end Continuum.FiniteHeight
