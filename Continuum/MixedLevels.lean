import Continuum.GroveOrder

/-! # Combining local level enumerations along a predense family -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

theorem Equal.dense (f : ∀ q ≤ p, ∃ r ≤ q, Equal r h T U) : Equal p h T U := by
  intro q l x
  constructor
  · intro m
    apply Through.dense
    intro r d
    obtain ⟨v,e,g⟩ := f r (d.trans l)
    exact ⟨v,e,(g v le_rfl x).mp (m.down (e.trans d))⟩
  intro m
  apply Through.dense
  intro r d
  obtain ⟨v,e,g⟩ := f r (d.trans l)
  exact ⟨v,e,(g v le_rfl x).mpr (m.down (e.trans d))⟩

theorem Good.dense (f : ∀ q ≤ p, ∃ r ≤ q, Good r h T) : Good p h T := by
  intro i d sh q l x m
  apply Through.dense
  intro r k
  obtain ⟨v,e,g⟩ := f r (k.trans l)
  exact ⟨v,e,g i d sh v le_rfl _ (fun j t => (m j t).down (e.trans k))⟩

/-- The output level agrees, entry for entry, with one of the local
solutions on a dense family below p. -/
theorem mix (h : Index ρ) (F : P → Level P θ ρ → Prop)
    (many : ∀ q ≤ p, ∃ r ≤ q, ∃ U, F r U) :
    ∃ T, ∀ q ≤ p, ∃ r ≤ q, ∃ U, (∃ s, r ≤ s ∧ F s U) ∧ Equal r h T U := by
  let W (_ : Unit) (U : Level P θ ρ) (r : P) := ∃ s, r ≤ s ∧ F s U
  have dense (a : Unit) (q) (l : q ≤ p) : ∃ r ≤ q, ∃ U, W a U r := by
    obtain ⟨r,d,U,v⟩ := many q l
    exact ⟨r,d,U,r,le_rfl,v⟩
  obtain ⟨G,f,D⟩ := select dense (by
    rintro _ U q r d ⟨v,l,w⟩
    exact ⟨v,d.trans l,w⟩)
  let T : Level P θ ρ := fun b i => traceBit (G ()) (fun U => U b i)
  refine ⟨T,fun q l => ?_⟩
  obtain ⟨v,d,U,m⟩ := (some_at ..).mp (f.total ()) q l
  obtain ⟨r,k,w⟩ := D () U v m v le_rfl
  have e (b) : Agree r h (T b) (U b) := fun i _ s t =>
    trace_at f _ (t.trans (k.trans (d.trans l))) (Value.down _ (t.trans k) m)
  exact ⟨r,k.trans d,U,w,Equal.of_entries
    (fun b => (Through.entry r h T b).change (e b))
    (fun b => (Through.entry r h U b).change (e b).symm)⟩

end Continuum.Preparation.Batch.Grove
end
