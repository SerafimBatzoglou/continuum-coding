module

public import Continuum.UnifiedData
public import Continuum.PowerOrder
public import Continuum.HereditaryOrder

/-! # Theorem C and the local order and ideal for the actual σₙ -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Unified
open Cardinal Language Template

universe u
variable {k : ℕ}

/-- The segment formula is tested in V on every set, including arguments
outside H. Both comparison tests run on the full square of H. -/
structure Good {m : ℕ} {D : Type u} (encode : D → V m) (lt : D → D → Prop)
    (segments : Existential Bool) (yes no : Existential Entry) : Prop where
  order : IsWellOrder D lt
  type : Nonempty (lt ≃r (LT.lt : Index m → _ → _))
  good : ∀ A : ZFSet.{0}, segments.inV (Ideal.inputs (r m) A) ↔
    ∃ y, ∀ z : ZFSet.{0}, z ∈ A ↔ ∃ x, lt x y ∧ (encode x).val = z
  compare : ∀ x y : V m, yes.inClass (entry (top m) x y) ↔
    ∃ a b, encode a = x ∧ encode b = y ∧ lt a b
  reject : ∀ x y : V m, no.inClass (entry (top m) x y) ↔
    ¬ ∃ a b, encode a = x ∧ encode b = y ∧ lt a b

/-- This formula is fixed before the extension or the choice of enumeration. -/
def localOrder (k : ℕ) (h : 3 ≤ k+2) : Existential Entry :=
  Catalog.positive true (Pointed.rows (Tower.Syntax.matrix (n := k) (by omega)))

variable (h : 3 ≤ k+2)
abbrev fixedMatrix := Tower.Syntax.matrix (n := k) (by omega)

def before (x y : V (k+1)) := (localOrder k h).inClass (entry (top (k+1)) x y)

theorem consequences
    (sat : (sigma (k+2) h).holds (Rel (Height.At (base (k+2))))) :
    (∃ lt, Good (fun x : Set (Points (k+1)) => (asSet x).val) lt
      (Prefix.formula (Lookup.project (fixedMatrix h))) (Catalog.positive false (Lookup.project (fixedMatrix h)))
      (Catalog.negative false (Lookup.project (fixedMatrix h)))) ∧
    Good (id : V (k+1) → _) (before h) (Prefix.formula (Pointed.rows (fixedMatrix h)))
      (localOrder k h) (Catalog.negative true (Pointed.rows (fixedMatrix h))) ∧
    ∀ x : V (k+1),
      ((Ideal.yes (fixedMatrix h)).inClass (Ideal.inputs (top (k+1)) x) ↔
        Checks.Subset mem x (top (k+1)) ∧ ¬ IsStationary (view x)) ∧
      ((Ideal.no (fixedMatrix h)).inClass (Ideal.inputs (top (k+1)) x) ↔
        ¬ (Checks.Subset mem x (top (k+1)) ∧ ¬ IsStationary (view x))) := by
  have s := (interpretation _ (fixedMatrix h)).mp sat
  obtain ⟨e,wo,ty,good,cmp⟩ := power_order (fixedMatrix h) s
  refine ⟨⟨e.listing.before,wo,ty,good,fun x y => (cmp x y).1,fun x y => (cmp x y).2⟩,
    ?_,ideal_definitions (fixedMatrix h) s⟩
  obtain ⟨a,ord,ot,g,delta⟩ := Pointed.hereditary_order (fixedMatrix h) s
  have eq : before h = (Pointed.listing a).before :=
    funext fun x => funext fun y => propext (delta x y).1
  rw [eq]
  refine ⟨ord,ot,g,?_,?_⟩
  · intro x y
    simpa only [localOrder,fixedMatrix,id_eq,exists_and_left,exists_eq_left] using (delta x y).1
  · intro x y
    simpa only [id_eq,exists_and_left,exists_eq_left] using (delta x y).2

theorem local_wellOrder
    (sat : (sigma (k+2) h).holds (Rel (Height.At (base (k+2))))) :
    IsWellOrder (V (k+1)) (fun x y => (localOrder k h).inClass (entry (top (k+1)) x y)) :=
  (consequences h sat).2.1.order

theorem successor_ideal
    (sat : (sigma (k+2) h).holds (Rel (Height.At (base (k+2))))) :
    2 ^ ℵ₀ = base (k+2) ∧ 2 ^ base k = base (k+2) ∧
    2 ^ base (k+1) = base (k+2) ∧
    ∀ x : V (k+1),
      ((Ideal.yes (fixedMatrix h)).inClass (Ideal.inputs (top (k+1)) x) ↔
        Checks.Subset mem x (top (k+1)) ∧ ¬ IsStationary (view x)) ∧
      ((Ideal.no (fixedMatrix h)).inClass (Ideal.inputs (top (k+1)) x) ↔
        ¬ (Checks.Subset mem x (top (k+1)) ∧ ¬ IsStationary (view x))) :=
  ⟨continuum _ h sat,plateau _ h sat k (by omega),plateau _ h sat (k+1) (by omega),
    (consequences h sat).2.2⟩

end Continuum.FiniteHeight.Unified
end
