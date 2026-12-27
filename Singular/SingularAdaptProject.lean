import SingularSignalTheorem
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Grove (Path Level Levels project projectLevel Agree Good moveTree through_iff agree_iff)

theorem prefixAt (reg : RegularHeight ρ) (cl : ShortClosed ρ R)
    (π : Projection R P) (i : Ix ρ) (x : Grove.Path R ρ) (a : R) :
    ∃ c ≤ a, ∃ y, Agree c i x (project π y) := by
  let D (j : Iio i) (t : R) := (x j.val).atCond t ∨ (x j.val)ᶜ.atCond t
  have g (j : Iio i) (t z : R) (l : z ≤ t) (m : D j t) : D j z :=
    m.imp (Value.down _ l) (Value.down _ l)
  obtain ⟨c,l,h⟩ := together reg cl (Continuum.Index.small i) a D
    (fun j t _ => Value.casesAt _ t) g
  classical
  let y (j : Ix ρ) : Value P := if (x j).atCond c then ⊤ else ⊥
  refine ⟨c,l,y,fun j t u d => ?_⟩
  change (x j).atCond u ↔ (y j).atCond (π.proj u)
  rcases h ⟨j,t⟩ with b|b
  · rw [show y j = ⊤ from ite_eq_left b]
    exact ⟨fun _ => trivial,fun _ => Value.down _ d b⟩
  rw [show y j = ⊥ from ite_eq_right (b _ le_rfl)]
  exact ⟨fun e => (b _ d e).elim,fun e => e.elim⟩

theorem goodAt (reg : RegularHeight ρ) (cl : ShortClosed ρ R)
    {T : Level P θ ρ} {h : Ix ρ} (g : Good (π.proj r) h T) :
    Good r h (projectLevel π T) := by
  intro i d sh c k x m
  apply Grove.Through.dense
  intro z l
  obtain ⟨w,e,y,v⟩ := prefixAt reg cl π i x z
  have wc := e.trans l
  have f : Grove.Through (π.proj w) i T y :=
    g i d sh _ (π.mono (wc.trans k)) y (fun j t =>
      through_iff.mp (((m j t).down wc).change (v.cut t.le)))
  exact ⟨w,e,(through_iff.mpr f).change v.symm⟩

theorem treeAt (reg : RegularHeight ρ) (cl : ShortClosed ρ R)
    (π : Projection R P) {B : Levels P θ ρ} (g : Grove.Tree B) :
    Grove.Tree (moveTree π B) :=
  ⟨fun a i => goodAt reg cl (g.good (π.proj a) i),
    fun _ i j t => (g.same _ i j t).lift _⟩

end Singular.Signal.Adapt
end
