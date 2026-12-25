module

public import Continuum.OrdinalSum
public import Continuum.Cantor

/-! # The arithmetic of natural number codes in pure membership syntax -/

@[expose] public section
namespace Continuum.Language
open Hereditary Cardinal Ordinal

namespace Segment

variable {X Y : Type} (A : Segment X) (B : Segment Y)

noncomputable def rectangle : Segment (X × Y) :=
  ofMap _ (A.toCodec.prod B.toCodec).inj (A.toCodec.prod B.toCodec).small

theorem rectangle_mem (z : H) :
    mem z (A.rectangle B).bound ↔ ∃ x, mem x A.bound ∧
      ∃ y, mem y B.bound ∧ z = pair x y := by
  rw [Segment.member]
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨_,A.inside x,_,B.inside y,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨u,rfl⟩ := (A.member _).mp hx
    obtain ⟨v,rfl⟩ := (B.member _).mp hy
    exact ⟨(u,v),rfl⟩

end Segment

namespace Context.Term
variable {Γ : Type 1} {C : Context Γ}

noncomputable def ordMul (o p : Γ → Ordinal.{0}) {s : ∀ γ, (o γ).card ≤ ℵ_ 2}
    {t : ∀ γ, (p γ).card ≤ ℵ_ 2} {u : ∀ γ, (o γ * p γ).card ≤ ℵ_ 2}
    (l : C.Term (fun γ => Hereditary.ord (o γ) (s γ)))
    (r : C.Term (fun γ => Hereditary.ord (p γ) (t γ))) :
    C.Term (fun γ => Hereditary.ord (o γ * p γ) (u γ)) := by
  let A := fun γ => Segment.standard (o γ) (s γ)
  let B := fun γ => Segment.standard (p γ) (t γ)
  let V := fun γ => (B γ).rectangle (A γ)
  let T : C.Term (fun γ => (V γ).bound) :=
    r.product l fun γ => Segment.rectangle_mem (B γ) (A γ)
  apply T.typeOf (BRel.lt.lex BRel.lt)
  intro γ
  let R := (LT.lt : (o γ).ToType → _ → Prop)
  let S := (LT.lt : (p γ).ToType → _ → Prop)
  apply BRel.typeOf_iff _ (V γ) (Prod.Lex S R)
  · rintro ⟨i,j⟩ ⟨k,l⟩
    change (BRel.lt.lex BRel.lt).rel (Hereditary.pair ((B γ).val i) ((A γ).val j))
      (Hereditary.pair ((B γ).val k) ((A γ).val l)) ↔ _
    rw [BRel.lex_pair,(B γ).inj.eq_iff,Prod.lex_def]
    exact or_congr (Segment.standard_mem _ _ _ _)
      (and_congr Iff.rfl (Segment.standard_mem _ _ _ _))
  · rw [type_prod_lex]
    change (typeLT (o γ).ToType) * (typeLT (p γ).ToType) = _
    rw [type_toType,type_toType]

theorem cardNat (i : ℕ) : (i : Ordinal.{0}).card ≤ ℵ_ 2 :=
  (Cardinal.lt_ord.mp (by rw [ord_aleph0]; exact natCast_lt_omega0 i)).le.trans Packing.bk

variable {a b : Γ → ℕ}

noncomputable def plus (x : C.Term (fun γ => nat (a γ))) (y : C.Term (fun γ => nat (b γ))) :
    C.Term (fun γ => nat (a γ + b γ)) := by
  have u (γ) : ((a γ : Ordinal.{0}) + b γ).card ≤ ℵ_ 2 := by
    rw [← Nat.cast_add]
    exact cardNat _
  exact (Tagged.add (fun γ => ↑(a γ)) (fun γ => ↑(b γ))
    (s := fun _ => cardNat _) (t := fun _ => cardNat _) (u := u) x y).congr
    fun γ => Subtype.ext (congrArg Ordinal.toZFSet (Nat.cast_add _ _).symm)

noncomputable def times (x : C.Term (fun γ => nat (a γ))) (y : C.Term (fun γ => nat (b γ))) :
    C.Term (fun γ => nat (a γ * b γ)) := by
  have u (γ) : ((a γ : Ordinal.{0}) * b γ).card ≤ ℵ_ 2 := by
    rw [← Ordinal.natCast_mul]
    exact cardNat _
  exact (ordMul (fun γ => ↑(a γ)) (fun γ => ↑(b γ))
    (s := fun _ => cardNat _) (t := fun _ => cardNat _) (u := u) x y).congr
    fun γ => Subtype.ext (congrArg Ordinal.toZFSet (Ordinal.natCast_mul _ _).symm)

end Context.Term
namespace Context
variable {Γ : Type 1} {C : Context Γ} {p q : Γ → Prop} {x y : Γ → H}

/-- Both outcomes admit positive certificates. -/
structure Both (C : Context Γ) (p : Γ → Prop) where
  yes : C.Code p
  no : C.Code (fun γ => ¬ p γ)

def Bounded.both (f : C.Bounded p) : C.Both p := ⟨f.code,f.neg.code⟩

namespace Both

def neg (f : C.Both p) : C.Both (fun γ => ¬ p γ) :=
  ⟨f.no,f.yes.congr fun _ => not_not.symm⟩

def and (f : C.Both p) (g : C.Both q) : C.Both (fun γ => p γ ∧ q γ) :=
  ⟨f.yes.and g.yes,(f.no.or g.no).congr fun _ => not_and_or.symm⟩

def or (f : C.Both p) (g : C.Both q) : C.Both (fun γ => p γ ∨ q γ) :=
  ⟨f.yes.or g.yes,(f.no.and g.no).congr fun _ => not_or.symm⟩

def congr (f : C.Both p) (h : ∀ γ, p γ ↔ q γ) : C.Both q :=
  ⟨f.yes.congr h,f.no.congr fun γ => not_congr (h γ)⟩

def iff (f : C.Both p) (g : C.Both q) : C.Both (fun γ => p γ ↔ q γ) :=
  ((f.and g).or (f.neg.and g.neg)).congr fun _ => by tauto

def up (f : C.Both p) {X : Type} (e : X → H) : (C.bind e).Both (fun z => p z.1) :=
  ⟨f.yes.up e,f.no.up e⟩

def cases [DecidablePred p] (f : C.Both p) (s : C.Term x) (t : C.Term y) :
    C.Term (fun γ => if p γ then x γ else y γ) := by
  refine ⟨(((f.yes.up id).and s.graph).or ((f.no.up id).and t.graph)).congr ?_⟩
  intro z
  by_cases h : p z.1 <;> simp [h]

end Both

namespace Term

def relation (s : C.Term x) (t : C.Term y) (R : BRel) :
    C.Both (fun γ => R.rel (x γ) (y γ)) := by
  let L := (C.known x).keep y
  let M := (C.given x).known y
  let test := R.check L M
  exact ⟨s.use ((t.keep x).use test.code),s.use ((t.keep x).use test.neg.code)⟩

def link {z : Γ → H} (s : C.Term x) (t : C.Term y) (r : C.Ref z) :
    C.Both (fun γ => Checks.Link mem (z γ) (x γ) (y γ)) := by
  let check := ((r.keep x).keep y).link ((C.known x).keep y) ((C.given x).known y)
  exact ⟨s.use ((t.keep x).use check.code),s.use ((t.keep x).use check.neg.code)⟩

variable {a b : Γ → ℕ}
theorem nat_mem_nat (i j : ℕ) : mem (nat i) (nat j) ↔ i < j := by
  simp only [nat,mem_ord,Nat.cast_lt]

noncomputable def natLt (s : C.Term (fun γ => nat (a γ))) (t : C.Term (fun γ => nat (b γ))) :
    C.Both (fun γ => a γ < b γ) :=
  (s.relation t BRel.lt).congr (fun γ => nat_mem_nat (a γ) (b γ))

noncomputable def natEq (s : C.Term (fun γ => nat (a γ))) (t : C.Term (fun γ => nat (b γ))) :
    C.Both (fun γ => a γ = b γ) :=
  (s.relation t BRel.eq).congr (fun _ => nat_inj.eq_iff)

noncomputable def pairNat (s : C.Term (fun γ => nat (a γ))) (t : C.Term (fun γ => nat (b γ)))
    (o : C.Ref (fun _ => O)) : C.Term (fun γ => nat (Cantor.pair (a γ) (b γ))) := by
  let x := s.plus t
  let rhs := (x.times (x.plus (numeral C 1))).plus ((numeral C 2).times t)
  let D := C.bind id
  let n := D.last nat
  let test := ((numeral (D.bind nat) 2).times n.term).natEq ((rhs.up id).up nat)
  let eq := ((C.last id).up nat).eq n
  refine ⟨(((Codec.naturals (o.up id)).someOf (eq.code.and test.yes))).congr ?_⟩
  rintro ⟨γ,z⟩
  constructor
  · rintro ⟨i,h,hi⟩
    change 2 * i = (a γ + b γ) * (a γ + b γ + 1) + 2 * b γ at hi
    rw [← Cantor.equation] at hi
    have : i = Cantor.pair (a γ) (b γ) := by omega
    exact h.trans (congrArg nat this)
  · intro h
    exact ⟨_,h,Cantor.equation _ _⟩

end Term
end Context
end Continuum.Language
