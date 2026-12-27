import SingularAdaptBoard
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

local notation "height" => Continuum.Preparation.Batch.height

open TableOrder.Sheet (slot slot_inj thin_slots)
open Board (Track Pattern times)
variable {L : Signal.Data I P}

theorem boardDensity (h : width 1 ≤ τ) (pow : τ ^ ℵ₀ ≤ τ) (sz : #I ≤ τ)
    (b : DenseSize τ P) : DenseSize τ (Board L) := by
  obtain ⟨U,u,d⟩ := b
  let S := {x : Board L | x.base ∈ U}
  let f (x : S) := ((⟨x.val.base,x.property⟩ : U),x.val.code,x.val.list)
  have inj : Function.Injective f := by
    rintro ⟨p,_⟩ ⟨q,_⟩ e
    obtain ⟨k,u⟩ := Prod.mk.inj e
    have kk : p.base = q.base := congrArg Subtype.val k
    apply Subtype.ext
    change p = q
    obtain ⟨g,h⟩ := Prod.mk.inj u
    have a : p.s = q.s := Set.Subset.antisymm (fun i l => (Board.recover h i l).1)
      (fun i l => (Board.recover h.symm i l).1)
    have b : p.d = q.d := congrArg Subtype.val (Prod.mk.inj g).1
    have c : p.bits = q.bits := congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj g).2).1
    have d : p.node = q.node := by
      funext x
      by_cases hx : x ∈ p.s
      · exact (Board.recover h x hx).2
      funext i
      exact (p.empty _ _ (.inl hx)).trans (q.empty _ _ (.inl (a ▸ hx))).symm
    cases p
    cases q
    congr
  have t := (infinite 1).trans h
  refine ⟨S,(mk_le_of_injective inj).trans (times t u (times t (patternBound h pow)
    (Board.few t pow (times t sz (trackBound h pow))))),?_⟩
  intro x
  obtain ⟨q,m,l⟩ := d x.base
  exact ⟨rebase x q,m,rebase_le l⟩

end Singular.Signal.Adapt
end
