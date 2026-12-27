import SingularWideConflict
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Zone
open Continuum SmallName Internal Language Value Cardinal Godel Ranks
open SingularProduct.Moving (Page Book signed mark signDense)
open BoolSet (inj name_mem applied groundTest noConst compose compSlot)
open Language.Matrix (add add_none add_some)
open SmallName.Compiled (t_and t_mem t_neg)
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] {α : Type} {p q : P}
    {T : SingularProduct.Moving.Table κ} {Q : Read.Queries} {u : Zone κ}

variable (u)

def read (A : I κ → Value P) : Book κ P where
  bit i := A (u.point (.flag i))
  absent i := A (u.point (.skip i))
  cell i k y := A (u.point (.cell i k y))

def entry (A : Book κ P) : Field κ → Value P
  | .flag z => A.bit z
  | .skip i => A.absent i
  | .cell i k y => A.cell i k y

def code (A : Book κ P) : I κ → Value P :=
  Function.extend u.point (entry A) (fun _ => ⊥)
theorem codeAt (A : Book κ P) (f : Field κ) : u.code A (u.point f) = entry A f :=
  u.pointInj.extend_apply _ _ _
theorem readCode (A : Book κ P) : u.read (u.code A) = A := by
  cases A
  simp only [read,codeAt,entry]

def Exact (A : I κ → Value P) (p : P) :=
  ∀ z, ∀ q ≤ p, (A z).atCond q → ∃ f, z = u.point f

theorem exactCode (A : Book κ P) (p : P) : u.Exact (u.code A) p := by
  classical
  intro z q _ h
  by_contra! d
  have n : ¬ ∃ f, u.point f = z := fun ⟨f,e⟩ => d f e.symm
  simp only [code,Function.extend,dite_eq_right n] at h
  exact h

theorem reflect {A : I κ → Value P} {B : Book κ P} (e : u.Exact A p)
    (l : q ≤ p) (same : (u.read A).SameAt B q) (z : I κ) :
    (A z).atCond q ↔ (u.code B z).atCond q := by
  by_cases hit : ∃ f, z = u.point f
  · obtain ⟨f,rfl⟩ := hit
    rw [codeAt]
    cases f with
    | flag i => exact same.1 i
    | skip i => exact same.2.1 i
    | cell i k y => exact same.2.2 _ k y
  exact ⟨fun d => (hit (e z q l d)).elim,fun d => (hit (u.exactCode B p z q l d)).elim⟩

def laws (T : SingularProduct.Moving.Table κ) (A : I κ → Value P) : Value P :=
  let forbid := fun b x y z => (Value.const P (u.Forbidden T b (pt x) (pt y) (pt z)))ᶜ
  let good := ⨅ x, (A x)ᶜ ⊔ Value.const P (∃ f, pt x = u.address f)
  let hit := ⨅ x : I κ, (Value.const P (u.Asked (pt x)))ᶜ ⊔
    ⨆ y, A y ⊓ Value.const P (u.Response (pt x) (pt y))
  let ok := ⨅ x, ⨅ y, (A y)ᶜ ⊔ ⨅ z, (A z)ᶜ ⊔
    (((A x)ᶜ ⊔ forbid true x y z) ⊓ ((A x)ᶜᶜ ⊔ forbid false x y z))
  good ⊓ (hit ⊓ ok)

structure LocalChecks (T : SingularProduct.Moving.Table κ) (A : I κ → Value P) (p : P) : Prop where
  exact : u.Exact A p
  answers : ∀ x : I κ, u.Asked (pt x) → ∀ q ≤ p, ∃ r ≤ q, ∃ y,
    (A y).atCond r ∧ u.Response (pt x) (pt y)
  excludes : ∀ x y z b, ∀ q ≤ p, (signed (A x) b).atCond q →
    (A y).atCond q → (A z).atCond q → ¬u.Forbidden T b (pt x) (pt y) (pt z)

theorem localChecks (A : I κ → Value P) (p : P) :
    (u.laws T A).atCond p ↔ u.LocalChecks T A p := by
  simp only [laws,inf_at,all_at,imp_at,some_at,noConst]
  constructor
  · rintro ⟨good,hit,no⟩
    refine ⟨?_,fun x d q l => hit x q l d q le_rfl,?_⟩
    · intro z q l w
      obtain ⟨f,e⟩ := (show ∃ f, pt z = u.address f from good z q l w)
      exact ⟨f,pt_inj e⟩
    · intro x y z b q l d e f
      have k := no x y q l e z q le_rfl f
      cases b
      · exact k.2 q le_rfl d
      exact k.1 q le_rfl d
  · intro h
    refine ⟨?_,fun x _ l d _ k => h.answers x d _ (k.trans l),?_⟩
    · intro x q l d
      obtain ⟨f,rfl⟩ := h.exact _ q l d
      exact (show ∃ j, pt (u.point f) = u.address j from ⟨f,rfl⟩)
    · intro x y q l m z r k f
      have no (b : Bool) (t : P) (g : t ≤ r) (s : (signed (A x) b).atCond t) :=
        h.excludes x y z b t (g.trans (k.trans l)) s ((A y).down (g.trans k) m)
          ((A z).down g f)
      exact ⟨no true,no false⟩

end Singular.Wide.Zone
end
