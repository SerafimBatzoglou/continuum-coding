module

public import Continuum.Context
public import Continuum.Table
public import Continuum.Assembly

/-! # Quantifying over small sets and relations via sets of ordered pairs in H -/

@[expose] public section
namespace Continuum.Language
open Hereditary Cardinal

structure Codec (X : Type) where
  val : X → H
  inj : Function.Injective val
  small : #X ≤ ℵ_ 2

namespace Codec
variable {X Y : Type} (a : Codec X) (b : Codec Y)

def view (s : H) : Set X := {x | mem (a.val x) s}

theorem view_onto : Function.Surjective a.view := by
  intro t
  obtain ⟨s,h⟩ := collect (fun x : t => a.val x.val)
    ((mk_subtype_le _).trans a.small)
  refine ⟨s,Set.ext fun x => (h (a.val x)).trans ?_⟩
  constructor
  · rintro ⟨y,e⟩
    exact a.inj e ▸ y.property
  · exact fun hx => ⟨⟨x,hx⟩,rfl⟩

noncomputable def prod : Codec (X × Y) where
  val z := pair (a.val z.1) (b.val z.2)
  inj := fun _ _ h => Prod.ext (a.inj (pair_inj h).1) (b.inj (pair_inj h).2)
  small := by
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' a.small b.small).trans_eq (mul_eq_self (aleph0_le_aleph _))

def relation (s : H) (x : X) (y : Y) : Prop := Checks.Link mem s (a.val x) (b.val y)

theorem relation_iff (s : H) (x : X) (y : Y) :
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
variable {Γ : Type u} {C : Context Γ}

def someSet (p : Γ → Set X → Prop)
    (f : (C.bind id).Code (fun z => p z.1 (a.view z.2))) :
    C.Code (fun γ => ∃ t, p γ t) :=
  Context.cover a.view a.view_onto f

def someRelation (p : Γ → (X → Y → Prop) → Prop)
    (f : (C.bind id).Code (fun z => p z.1 (a.relation b z.2))) :
    C.Code (fun γ => ∃ R, p γ R) :=
  Context.cover (a.relation b) (a.relation_onto b) f

variable {ρ : Cardinal.{0}} (h : ρ ≤ ℵ_ 2)

noncomputable def ordinal : Codec (Index ρ) where
  val i := ord (Index.rank i) ((lt_ord.mp (Index.rank_lt i)).le.trans h)
  inj := by
    intro i j eq
    exact Index.rank_inj (Ordinal.toZFSet_injective (congrArg Subtype.val eq))
  small := (mk_ord_toType _).le.trans h

@[simp] theorem ordinal_mem (i j : Index ρ) :
    mem ((ordinal h).val i) ((ordinal h).val j) ↔ i < j :=
  by simp only [ordinal,mem_ord,Index.rank_lt_rank]

noncomputable def carrier := ord ρ.ord ((card_ord _).le.trans h)

theorem member (x : H) :
    mem x (carrier h) ↔ ∃ i, (ordinal h).val i = x := by
  constructor
  · intro hx
    obtain ⟨o,lt,rfl⟩ := member_ord hx
    refine ⟨Index.ofOrd o lt,Subtype.ext ?_⟩
    exact congrArg Ordinal.toZFSet (Index.rank_ofOrd lt)
  · rintro ⟨i,rfl⟩
    simpa only [ordinal,carrier,mem_ord] using Index.rank_lt i

noncomputable def domain (c : C.Ref (fun _ => carrier h)) : C.Domain (ordinal h).val :=
  ⟨_,c,member h⟩

theorem ordinal_mu (i : Mu) :
    (ordinal aleph12.le).val i = (Assembly.atMu i).val := rfl

noncomputable def natural : Codec ℕ :=
  ⟨nat,nat_inj,mk_nat.le.trans (aleph0_le_aleph _)⟩

noncomputable def naturals (c : C.Ref (fun _ => O)) : C.Domain natural.val :=
  ⟨O,c,fun _ => ⟨mem_O,by rintro ⟨n,rfl⟩; exact nat_mem n⟩⟩

end Codec
end Continuum.Language
