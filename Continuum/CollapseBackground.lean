import Continuum.PointedRegularity

/-! # The set versions of Mostowski collapse and Cantor–Bernstein in a Boolean extension -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)
open Pointed (origin pairs)
open Template.Boolean (rowCert powerDomain topSet smallDomain)
variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}

variable {f : Obj P} {g h : Points m → Obj P} {i j : Points m}

/-- Extensionality must persist on every subcone and refers to the full
predecessor sets in the extension. -/
def ExtensionalAt (p : P) (R : α → α → Value P) :=
  ∀ q ≤ p, ∀ i j, (∀ k, Same q (R k i) (R k j)) → i = j

/-- No name for a descending sequence, using the ZFC sequence
characterization of well-foundedness for set relations. -/
def FoundedAt (p : P) (R : α → α → Value P) :=
  ∀ q ≤ p, ∀ f : ℕ → α → Value P,
    (∀ (n : ℕ) (i j : α), ∀ r ≤ q, (f n i).atCond r → (f n j).atCond r → i = j) →
    ¬ (downSequence R f).atCond q

/-- Jech, Set Theory, Thm 6.15(i), p. 69. Set case, arbitrary ground
index set and arbitrary named relation. The isomorphism is given by
the names of its values. There is no size bound on those names. -/
structure Jech615 : Prop where
  existence : ∀ {P : Type} [Preorder P] [Nonempty P] {I : Type} (p : P) (R : I → I → Value P),
    FoundedAt p R → ExtensionalAt p R →
    dense p fun q => ∃ g : I → Obj P, RealizesRelation q R g
  uniqueness : ∀ {P : Type} [Preorder P] [Nonempty P] {I : Type} (p : P) (R : I → I → Value P),
    FoundedAt p R → ExtensionalAt p R → ∀ g h : I → Obj P,
    RealizesRelation p R g → RealizesRelation p R h → ∀ i, (g i =ᴮ h i).atCond p

variable {R : α → α → Value P}
omit [Nonempty P] in
theorem collapse_hypotheses (a : (defect R)ᶜ.atCond p) :
    FoundedAt p R ∧ ExtensionalAt p R := by
  refine ⟨fun q l f _ h => a q l (right_at (pick_at f h)),?_⟩
  intro q l i j h
  by_contra e
  apply a q l
  apply left_at
  exact pick_at i (pick_at j ⟨e,(all_at ..).mpr fun k => (Compiled.agree_at ..).mpr (h k)⟩)

/-- A function from the range of the name family Y into the ground
index set I. Its equality test includes both functionality on equal
arguments and injectivity. -/
structure EmbedsRange {I J : Type} (p : P) (Y : J → Obj P) (f : J → I → Value P) : Prop where
  total : ∀ j, (⨆ i, f j i).atCond p
  exactEq : ∀ j k i l, ∀ q ≤ p, (f j i).atCond q → (f k l).atCond q →
    ((Y j =ᴮ Y k).atCond q ↔ i = l)

/-- Jech, Set Theory, Thm 3.2. Cantor–Bernstein for a ground index
set I and the range of an arbitrary family of names. Both injections
are required. No specified image or rank bound is supplied. -/
def Jech32 : Prop :=
  ∀ {P : Type} [Preorder P] [Nonempty P] {I J : Type} (p : P)
    (Y : J → Obj P) (a : I → Obj P) (f : J → I → Value P),
    Separated p a → (∀ i, (a i ∈ᴮ family Y).atCond p) → EmbedsRange p Y f →
    dense p fun q => ∃ g : I → Obj P, Separated q g ∧ (family g =ᴮ family Y).atCond q

end Continuum.FiniteHeight.Values
end
