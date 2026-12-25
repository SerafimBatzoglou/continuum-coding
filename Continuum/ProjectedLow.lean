module

public import Continuum.BooleanExclusion
public import Continuum.Descend

/-! # The bound on low edges is absolute through projections -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

variable {R : Type} [Preorder R] {p : R}

/-- The name upstairs is arbitrary, including the decisions for the coding map.
Only its bit sequence is constrained to come from below. -/
theorem pulled_enum (π : Projection R P) {r : ℕ → Value P} {i : Mu}
    (code : CodesAt (fun n => pull π (r n)) i p) :
    Nonempty (Bits.Enumeration (bits r) (Projection.id _) (π.proj p) i) := by
  obtain ⟨e⟩ := enumerates code
  let a : Bits.Enumeration (bits r) π p i :=
    ⟨e.value,e.stable,e.total,e.inside,e.onto,e.order⟩
  exact ⟨a.descend (fun _ _ => Value.regular _)⟩

theorem projected_low {I : Type} {β : Mu} {x : I → Real P} {a b c : I}
    (h : Exclusion.LowAt (pack ∘ x) β a b c) (π : Projection R P) (p : R) :
    (low (columns (liftReal π (x a)) (liftReal π (x b)) (liftReal π (x c))) β).atCond p := by
  intro q _ g
  obtain ⟨u,_,i,le,code⟩ := g q le_rfl
  have eq := funext (columns_pull π (x a) (x b) (x c))
  rw [eq] at code
  have e := pulled_enum π code
  rw [packed] at e
  exact le.not_gt (h _ _ e.some)

open Cardinal Exclusion
variable {j : Mu} {X Y : Type} {tag : V → Mu} {z : V → Mu → Mu}

theorem thinned_rows (groups : Supplies j tag z) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inj : Function.Injective z) (x : Kappa → Real (Level (Labels.label tag z) X Y)) :
    ∃ (J : Type) (f : J ↪ Kappa) (β : Mu), ℵ₁ < #J ∧ Labels.zero < β ∧
      Rows j (LowAt (pack ∘ (x ∘ f)) β) := by
  have big : ℵ₁ < #Kappa := by
    rw [show #Kappa = ℵ_ 2 from mk_ord_toType _]
    exact aleph_lt_aleph.mpr (by simp)
  choose u small read _ using fun i => (pack (x i)).nice Level.ccc (pack_regular _)
  obtain ⟨J,f,β,b,pos,s⟩ := rows groups ch big inj u small
  refine ⟨J,f,β,b,pos,?_⟩
  have e : Below (u ∘ f) β = LowAt (pack ∘ (x ∘ f)) β := by
    unfold Below LowAt
    simp only [Function.comp_apply,read]
  rwa [← e]

end Continuum.BooleanTest
end
