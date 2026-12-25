import Continuum.LocalPositiveKey

/-! # The forward implication for every literal of the adjusted key -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V : Type} [Preorder P] [Preorder R] {p q : P}
  {a : A (V × Mu)} {s : Set V} {z w : V → Mu → Mu}
  {x y u : V}

variable {m : ℕ} {t : Rows m P} {π : Projection P (A Data)} {v : Vertices} {i j : Mu}

open SmallName Test Language Source Presentation Presented


variable {δ : Mu} {g : Domain → Vertices} {X : Domain → Real P}

open Bottom
open Iteration (Plan)

theorem requested (b : Basis R m 0) (π : Projection P (A Data)) (t : Rows m P)
    (ρ : Projection R (Combined (codes π t))) (j : Index (height 1)) (d : Bool) :
    pull (compose ρ (Combined.prior _)) (lit (t.key j) d) ≤ test R (tag j d) := by
  let g : Domain ↪ Vertices := ⟨fun y => (j,y),fun _ _ h => congrArg Prod.snd h⟩
  let u := fun _ : Vertices => tag j d
  let z := fun v => liftReal ρ (Combined.real (codes π t) (g v))
  let δ := compose ρ (Combined.prior _)
  intro p h
  apply test_at.mpr
  refine fun q l => ⟨q,le_rfl,z,positive b (compose δ π) (g := g) (u := u) (fun _ => rfl)
    (Value.down (pull δ (lit (t.key j) d)) l h) ?_⟩
  intro r k c d' e dist n
  have D : Distinct (g c) (g d') (g e) :=
    ⟨g.injective.ne dist.1,g.injective.ne dist.2.1,g.injective.ne dist.2.2⟩
  unfold z
  rw [columns_pull,Combined.column _ _ _ _ D]
  apply codes_at (p := δ.proj r) (π := π) (t := t) (f := u)
  intro v m
  simp only [mem_insert_iff,mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl <;> exact marked_at.mpr ⟨d,rfl,k⟩

theorem forward [Nonempty P] {T : Iteration.Trees (FinalBase m (codes π t)) (Places m)}
    (D : Plan T) (b : Basis D.Cond m 0) (j : Index (height 1)) (d : Bool) :
    lit ((t.move (priorPlan D)).key j) d ≤ test D.Cond (tag j d) := by
  rw [move_key,← Table.pull_lit]
  exact requested b π t (compose D.initial (Projection.left _ _)) j d

end Continuum.Preparation.Batch.Arrays
end
