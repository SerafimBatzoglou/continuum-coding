import Continuum.TermValues

/-! # Context independence for the lexicographic comparisons in ordinal arithmetic -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}
namespace Compiled
open Hereditary BooleanTest.Game
variable {Γ Δ : Type 1} {C : Context Γ} {D : Context Δ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}
abbrev Binary (P : Type) [Preorder P] [Nonempty P] := Obj P → Obj P → Value P

def Reads (R : BRel) (r : Binary P) :=
  ∀ ⦃Γ : Type 1⦄ ⦃C : Context Γ⦄ ⦃a b : Γ → H⦄ (A : C.Ref a) (B : C.Ref b) (v : C.Slot → Obj P),
    truth (R.check A B).formula v = r (v A.slot) (v B.slot)

def project (k : Bool) (r : Binary P) (x y : Obj P) :=
  ⨆ a : Obj P, a ∈ᴮ x ⊓ ⨆ u : Obj P, u ∈ᴮ a ⊓
    ⨆ b : Obj P, b ∈ᴮ x ⊓ ⨆ w : Obj P, w ∈ᴮ b ⊓
      (x =ᴮ bSet.pair u w ⊓ r (if k then w else u) y)

namespace Reads
variable {R S : BRel} {r s : Binary P}

theorem lt : Reads BRel.lt (fun x y : Obj P => x ∈ᴮ y) := fun _ _ _ _ _ _ _ => t_mem ..
theorem eq : Reads BRel.eq (fun x y : Obj P => x =ᴮ y) := fun _ _ _ _ _ _ _ => t_eq ..

theorem flip (h : Reads R r) : Reads R.flip (fun x y => r y x) :=
  fun _ _ _ _ x y v => h y x v

theorem and (h : Reads R r) (g : Reads S s) :
    Reads (R.and S) (fun x y => r x y ⊓ s x y) := by
  intro Γ C a b x y v
  simp only [BRel.and,Context.Bounded.and,t_and,h x y,g x y]

theorem or (h : Reads R r) (g : Reads S s) :
    Reads (R.or S) (fun x y => r x y ⊔ s x y) := by
  intro Γ C a b x y v
  simp only [BRel.or,Context.Bounded.or,truth_or,h x y,g x y]

theorem proj (h : Reads R r) (k : Bool) : Reads (R.proj k) (project k r) := by
  intro Γ C a b x y v
  unfold Reads at h
  cases k <;> simp only [BRel.proj,Context.Ref.bex,Context.Bounded.and,Context.Ref.pair,
    truth_exists,t_and,truth_pair,h,Context.Ref.up,Context.last,Language.Matrix.add_none,
    Language.Matrix.add_some,project,Bool.false_eq_true,ite_false,ite_true]

end Reads

def lex (P : Type) [Preorder P] [Nonempty P] : Binary P :=
  let l : Binary P := fun x y => x ∈ᴮ y
  let e : Binary P := fun x y => x =ᴮ y
  let both := fun k r x y => project k (fun u w => project k r w u) y x
  fun x y => both false l x y ⊔ (both false e x y ⊓ both true l x y)

theorem reads_lex (P : Type) [Preorder P] [Nonempty P] : Reads Tagged.order (lex P) :=
  (((Reads.lt.proj false).flip.proj false).flip).or
    ((((Reads.eq.proj false).flip.proj false).flip).and
      (((Reads.lt.proj true).flip.proj true).flip))

def bij (A B f : Obj P) :=
  total A f B ⊓ ((⨅ y : Obj P, y ∈ᴮ B ⟹ ⨆ x : Obj P, x ∈ᴮ A ⊓ link f x y) ⊓
    ((⨅ x : Obj P, x ∈ᴮ A ⟹ ⨅ y : Obj P, y ∈ᴮ B ⟹ ⨅ z : Obj P, z ∈ᴮ B ⟹
      (link f x y ⟹ (link f x z ⟹ y =ᴮ z))) ⊓
      ⨅ y : Obj P, y ∈ᴮ B ⟹ ⨅ x : Obj P, x ∈ᴮ A ⟹ ⨅ z : Obj P, z ∈ᴮ A ⟹
        (link f x y ⟹ (link f z y ⟹ x =ᴮ z))))

def imageLt (B f x y : Obj P) :=
  ⨆ i : Obj P, i ∈ᴮ B ⊓ ⨆ j : Obj P, j ∈ᴮ B ⊓
    (link f x i ⊓ (link f y j ⊓ i ∈ᴮ j))

def agree (x y : Value P) := (x ⟹ y) ⊓ (y ⟹ x)

def isoGraph (r : Binary P) (A B f : Obj P) :=
  bij A B f ⊓ ⨅ x : Obj P, x ∈ᴮ A ⟹ ⨅ y : Obj P, y ∈ᴮ A ⟹ agree (r x y) (imageLt B f x y)

def orderType (r : Binary P) (A B : Obj P) :=
  ordinalValue B ⊓ ⨆ f : Bag P, isoGraph r A B f.val

section
variable {Γ : Type 1} {C : Context Γ} {a b g : Γ → H} (A : C.Ref a) (B : C.Ref b)
    (F : C.Ref g) (v : C.Slot → Obj P)

theorem bij_value :
    truth (F.bij A B).formula v = bij (v A.slot) (v B.slot) (v F.slot) := by
  simp only [Context.Ref.bij,Context.Bounded.and,Context.Ref.ball,Context.Ref.bex,
    Context.Ref.link,Context.Ref.eq,Context.Bounded.imp,Context.Ref.up,Context.last,
    truth_exists,truth_link,truth_imp,truth,Language.Matrix.add_none,Language.Matrix.add_some]
  rfl

theorem image_value {a' b' : Γ → H} (X : C.Ref a') (Y : C.Ref b') :
    truth (F.imageLt B X Y).formula v = imageLt (v B.slot) (v F.slot) (v X.slot) (v Y.slot) := by
  simp only [Context.Ref.imageLt,Context.Ref.bex,Context.Bounded.and,
    Context.Ref.link,Context.Ref.inside,Context.Ref.up,Context.last,truth_exists,truth_link,truth,
    Language.Matrix.add_none,Language.Matrix.add_some]
  rfl

theorem type_value {R : BRel} {r : Binary P} (rd : Reads R r) :
    val v (R.typeCheck A B).formula = orderType r (v A.slot) (v B.slot) := by
  have inf := aleph0_le_aleph (2 : Ordinal.{0})
  unfold Reads at rd
  simp only [val,BRel.typeCheck,Context.Code.and,Context.any,Context.Bounded.code,
    cert_and _ inf,cert_fromBounded _ inf,cert_ex _ inf,Context.Ref.ord,truth_ordinal,
    Context.Bounded.and,Context.Ref.bij,Context.Ref.ball,Context.Bounded.iff,Context.Bounded.congr,
    Context.Bounded.imp,truth_imp,truth,rd,Context.Ref.imageLt,Context.Ref.bex,Context.Ref.link,
    Context.Ref.eq,Context.Ref.inside,truth_exists,truth_link,Context.Ref.up,Context.last,
    Language.Matrix.add_none,Language.Matrix.add_some]
  rfl

end

end Compiled

end Continuum.SmallName
end
