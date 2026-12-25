import Continuum.AdjustedSheet

/-! # Paths and restrictions of enumerated levels over a preceding forcing -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

abbrev Path (P : Type) [Preorder P] (ρ : Cardinal.{0}) := Index ρ → Value P
abbrev Level (P : Type) [Preorder P] (θ ρ : Cardinal.{0}) := Index θ → Path P ρ

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

def Agree (p : P) (i : Index ρ) (x y : Path P ρ) :=
  ∀ j < i, Same p (x j) (y j)

theorem Agree.refl (p : P) (i : Index ρ) (x : Path P ρ) : Agree p i x x :=
  fun _ _ _ _ => Iff.rfl

theorem Agree.symm (a : Agree p i x y) : Agree p i y x :=
  fun j l q d => (a j l q d).symm

theorem Agree.trans (a : Agree p i x y) (b : Agree p i y z) : Agree p i x z :=
  fun j l q d => (a j l q d).trans (b j l q d)

theorem Agree.down (a : Agree p i x y) (l : q ≤ p) : Agree q i x y :=
  fun j m r k => a j m r (k.trans l)

theorem Agree.cut (a : Agree p i x y) (l : j ≤ i) : Agree p j x y :=
  fun _ m => a _ (m.trans_le l)

theorem Agree.dense (g : ∀ q ≤ p, ∃ r ≤ q, Agree r i x y) : Agree p i x y := by
  intro j l q k
  constructor
  · intro m
    apply Value.regular
    intro r d
    obtain ⟨s,e,f⟩ := g r (d.trans k)
    exact ⟨s,e,(f j l s le_rfl).mp (Value.down _ (e.trans d) m)⟩
  · intro m
    apply Value.regular
    intro r d
    obtain ⟨s,e,f⟩ := g r (d.trans k)
    exact ⟨s,e,(f j l s le_rfl).mpr (Value.down _ (e.trans d) m)⟩

def Through (p : P) (i : Index ρ) (T : Level P θ ρ) (x : Path P ρ) :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ b, Agree r i x (T b)

theorem Through.entry (p : P) (i : Index ρ) (T : Level P θ ρ) (b : Index θ) :
    Through p i T (T b) := fun q _ => ⟨q,le_rfl,b,Agree.refl _ _ _⟩

theorem Through.down (a : Through p i T x) (l : q ≤ p) : Through q i T x :=
  fun r k => a r (k.trans l)

theorem Through.cut (a : Through p i T x) (l : j ≤ i) : Through p j T x := by
  intro q d
  obtain ⟨r,k,b,w⟩ := a q d
  exact ⟨r,k,b,w.cut l⟩

theorem Through.change (a : Through p i T x) (l : Agree p i x y) : Through p i T y := by
  intro q d
  obtain ⟨r,k,b,w⟩ := a q d
  exact ⟨r,k,b,(l.symm.down (k.trans d)).trans w⟩

theorem Through.dense (g : ∀ q ≤ p, ∃ r ≤ q, Through r i T x) : Through p i T x := by
  intro q l
  obtain ⟨r,d,f⟩ := g q l
  obtain ⟨s,k,b,w⟩ := f r le_rfl
  exact ⟨s,k.trans d,b,w⟩

def Equal (p : P) (i : Index ρ) (T U : Level P θ ρ) :=
  ∀ q ≤ p, ∀ x, Through q i T x ↔ Through q i U x

theorem Equal.of_entries (g : ∀ a, Through p i T (U a)) (f : ∀ a, Through p i U (T a)) :
    Equal p i T U := by
  intro q l x
  constructor
  · intro m r k
    obtain ⟨s,d,a,w⟩ := m r k
    obtain ⟨v,e,b,h⟩ := f a s (d.trans (k.trans l))
    exact ⟨v,e.trans d,b,(w.down e).trans h⟩
  · intro m r k
    obtain ⟨s,d,a,w⟩ := m r k
    obtain ⟨v,e,b,h⟩ := g a s (d.trans (k.trans l))
    exact ⟨v,e.trans d,b,(w.down e).trans h⟩

theorem Equal.cut (a : Equal p i T U) (l : j ≤ i) : Equal p j T U :=
  .of_entries (fun b => ((a p le_rfl _).mpr (.entry p i U b)).cut l)
    (fun b => ((a p le_rfl _).mp (.entry p i T b)).cut l)

theorem Equal.down (a : Equal p i T U) (l : q ≤ p) : Equal q i T U :=
  fun r k => a r (k.trans l)

theorem Equal.trans (a : Equal p i T U) (b : Equal p i U V) : Equal p i T V :=
  fun q l x => (a q l x).trans (b q l x)

theorem Equal.symm (a : Equal p i T U) : Equal p i U T :=
  fun q l x => (a q l x).symm

end Continuum.Preparation.Batch.Grove
end
