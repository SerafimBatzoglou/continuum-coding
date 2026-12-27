import OmegaAD.Criteria
import OmegaAD.MixedBook

/-! Scope of the general iteration results. A displayed step has
a total mixed presentation, independent of the scheduling rule.
The right-hand sides of the order tests contain only the row data,
pay functions, fixed ground sorts and the two Boolean inputs. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Cardinal OmegaAD.Tree Neutral.Long
variable {P : Type} [Preorder P] {e : Table} {T : I → Ground} {R : Rel P} {A : Value P}

structure Printed (A : Value P) (R : Rel P) : Prop where
  good : ∀ Γ p, (Truth.good R Γ).atCond p ↔ Γ.Good R p
  ready : ∀ x p, (Truth.ready R x).atCond p ↔ x.Ready R p
  same : ∀ Γ Δ : Scroll P, ∀ p, (Truth.same Γ Δ).atCond p ↔ Same Γ Δ p
  refinement : ∀ x y : Sheet P, ∀ p, (Truth.refines x y).atCond p ↔ Refines x y p
  high : ∀ x, (system A R).le x none = ⊤
  low : ∀ y, (system A R).le none (some y) = (A ⊓ Truth.ready R y)ᶜ
  order : ∀ x y, (system A R).le (some x) (some y) =
    (A ⊓ Truth.ready R y)ᶜ ⊔ (A ⊓ (Truth.ready R x ⊓ Truth.refines x y))
  mixtures : ∀ (C : Code A R) (p q : P × Option J),
    C.order.le p q ↔ p.1 ≤ q.1 ∧ (mixed C p.2 q.2).atCond p.1
  countable : ∀ (U X : Type) [Countable U] [Countable X] (r : U → X → Value P) p,
    ∃ q ≤ p, ∃ f : U → Set X, ∀ i x, ∀ z ≤ q, (r i x).atCond z ↔ x ∈ f i
  codes : ∀ (U : Type) [Countable U] (w : Proposed P U) p, ∃ q ≤ p, ∃ x, CoveredList w q x
  coverage : ∀ (U : Type) [Countable U] (w : Wanted P U) p, ∃ q ≤ p, ∃ x, Covered w q x

theorem printed (h : Quiet P) (A : Value P) (R : Rel P) : Printed A R :=
  ⟨fun _ _ => Truth.good_at,fun _ _ => Truth.ready_at,fun _ _ _ => Truth.same_at,
    fun _ _ _ => Truth.refines_at, compare_blank A R,compare_missing A R,compare_present A R,
    mixed_order,
    fun _ _ _ _ => decideRows h,fun _ _ => coverList h,fun _ _ => capture h⟩

structure StageTest (e : Table) (T : I → Ground) (A : Value P) (R : Rel P) : Prop where
  prefixSound : Sound P
  prefixProtected : Protected e T P
  normal : A ≤ Rel.normal R
  branchless : InnerSparse A R Unit
  auxiliary : ∀ D : Roots T, source e D.support → InnerSparse A R D.Cond
  truth : Printed A R

def Display (e : Table) (T : I → Ground) (W : Program) (i : J) : Prop :=
  let _ := W.before i
  ∃ A : Value (Prior i), ∃ R : Rel (Prior i), StageTest e T A R ∧
    ∃ C : Code A R, W i = C.order

theorem display {W : Program} {B : J → Page} {i : J} (as61 : AS61)
    (s : @Sound (Prior i) (W.before i))
    (pr : @Protected e T (Prior i) (W.before i))
    (w : Written e T B W i) : Display e T W i := by
  let _ := W.before i
  let R := request (B i) i
  have a := applicable as61 s pr R
  exact ⟨_,R,⟨s,pr,a.typed,a.inner.1,a.inner.2,printed s.old _ _⟩,w⟩

end OmegaAD.CS
