module

public import Continuum.HeightOrder

/-! # Witnesses for products, restrictions and maxima in V height -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language Cardinal Ordinal
variable {height : ℕ}

namespace Context.Term

variable {Γ : Type 1} {C : Context height Γ} {a b d : Γ → V height}

def computeTwo (s : C.Term a) (t : C.Term b) (f : V height → V height → V height → Prop)
    (check : ∀ {Δ : Type 1} {D : Context height Δ} {x y z : Δ → V height}, D.Ref x → D.Ref y → D.Ref z →
      D.Code (fun δ => f (x δ) (y δ) (z δ)))
    (valid : ∀ γ z, f (a γ) (b γ) z ↔ z = d γ) : C.Term d := by
  let A := C.bind (id : V height → V height)
  let x := fun z : Γ × V height => a z.1
  let y := fun z : Γ × V height => b z.1
  refine ⟨(s.up id).use (((t.up id).keep x).use ?_)⟩
  exact (check ((A.known x).keep y) ((A.given x).known y)
    (((C.last id).keep x).keep y)).congr fun z => valid z.1 z.2

def typeOf (s : C.Term a) (R : BRel height) (valid : ∀ γ z, R.TypeOf (a γ) z ↔ z = d γ) :
    C.Term d := by
  let x := fun z : Γ × V height => a z.1
  exact ⟨(s.up id).use ((R.typeCheck ((C.bind id).known x)
    ((C.last id).keep x)).congr fun z => valid z.1 z.2)⟩

def Product (A B Z : V height) : Prop :=
  (∀ p, mem p Z → ∃ x, mem x A ∧ ∃ y, mem y B ∧ p = FiniteHeight.pair x y) ∧
  ∀ x, mem x A → ∀ y, mem y B → ∃ p, mem p Z ∧ p = FiniteHeight.pair x y

def productCheck (A : C.Ref a) (B : C.Ref b) (Z : C.Ref d) :
    C.Code (fun γ => Product (a γ) (b γ) (d γ)) := by
  let i := ((C.last id).up id).up id
  let j := ((C.bind id).last id).up id
  let k := ((C.bind id).bind id).last id
  let sub := Z.ball ((A.up id).bex (((B.up id).up id).bex (i.pair j k)))
  let all := A.ball ((B.up id).ball (((Z.up id).up id).bex (k.pair i j)))
  exact (sub.and all).code

def product (s : C.Term a) (t : C.Term b)
    (h : ∀ γ p, mem p (d γ) ↔ ∃ x, mem x (a γ) ∧
      ∃ y, mem y (b γ) ∧ p = FiniteHeight.pair x y) : C.Term d := by
  refine s.computeTwo t Product productCheck ?_
  intro γ z
  constructor
  · rintro ⟨sub,all⟩
    apply FiniteHeight.ext
    intro p
    rw [h]
    refine ⟨sub p,?_⟩
    rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨_,m,rfl⟩ := all _ hx _ hy
    exact m
  · rintro rfl
    exact ⟨fun p => (h γ p).mp,fun x hx y hy =>
      ⟨_,(h γ _).mpr ⟨x,hx,y,hy,rfl⟩,rfl⟩⟩

def Restriction (R : BRel height) (A B Z : V height) : Prop :=
  Checks.Subset mem Z A ∧ ∀ x, mem x A → (mem x Z ↔ R.rel x B)

def restrictionCheck (R : BRel height) (A : C.Ref a) (B : C.Ref b) (Z : C.Ref d) :
    C.Code (fun γ => Restriction R (a γ) (b γ) (d γ)) :=
  ((Z.subset A).and (A.ball (((C.last id).inside (Z.up id)).iff
    (R.check (C.last id) (B.up id))))).code

def restrict (s : C.Term a) (t : C.Term b) (R : BRel height)
    (h : ∀ γ x, mem x (d γ) ↔ mem x (a γ) ∧ R.rel x (b γ)) : C.Term d := by
  refine s.computeTwo t (Restriction R) (restrictionCheck R) ?_
  intro γ z
  constructor
  · rintro ⟨sub,iff⟩
    apply FiniteHeight.ext
    intro p
    rw [h]
    exact ⟨fun m => ⟨sub _ m,(iff _ (sub _ m)).mp m⟩,fun m => (iff _ m.1).mpr m.2⟩
  · rintro rfl
    exact ⟨fun x m => ((h _ x).mp m).1,fun x m => by rw [h,and_iff_right m]⟩

def MaxTest (a b z : V height) : Prop :=
  (mem a b ∧ z = b) ∨ (¬mem a b ∧ z = a)

open scoped Classical in
def maximum (s : C.Term a) (t : C.Term b)
    (h : ∀ γ, if _ : mem (a γ) (b γ) then b γ = d γ else a γ = d γ) : C.Term d := by
  classical
  apply s.computeTwo t MaxTest
  · intro Δ D x y z l r u
    exact (((l.inside r).and (u.eq r)).or ((l.inside r).neg.and (u.eq l))).code
  · intro γ z
    specialize h γ
    by_cases e : mem (a γ) (b γ) <;> simp [e] at h <;> simp [MaxTest,e,← h]

end Context.Term
end Continuum.FiniteHeight
