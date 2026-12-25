import Continuum.SheetDecisions

/-! # Preservation of closure points by local lower bounds -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
variable {P R : Type} [Preorder P] [Preorder R] {κ τ : Cardinal.{0}} {I : Type}
    {p q : P} {a c d : R} {U : Set R}

namespace Ranked
variable {G : Ranked R P κ}

theorem Fuses.points (s : G.Fuses τ) {ρ : Cardinal.{0}} (le : ρ ≤ κ)
    (cp : ClosurePoints ρ P) : ClosurePoints ρ R := by
  intro X sz F one a b
  let J := X × Index ρ
  have card : #J ≤ #(Index κ) :=
    (Iteration.ListName.prod s.reg.unct.le (sz.le.trans le)
      ((mk_ord_toType _).le.trans le)).trans_eq (mk_ord_toType _).symm
  obtain ⟨e⟩ := (le_def _ _).mp card
  let W (x : J) := Settled (F x.1 x.2)
  let goal := Function.extend e W (fun _ _ => True)
  have eq (x : J) : goal (e x) = W x := e.injective.extend_apply _ _ _
  obtain ⟨H,ch,meet⟩ := history s a goal (by
    intro i c _
    by_cases m : ∃ x, e x = i
    · obtain ⟨x,rfl⟩ := m
      rw [eq]
      exact settle _ c
    unfold goal
    rw [Function.extend_apply' _ _ _ m]
    exact ⟨c,le_rfl,trivial⟩)
  let F' (x : X) (i : Index ρ) := (H (e (x,i))).reports (F x i)
  obtain ⟨p,l,h,t,d⟩ := cp X sz F' (fun x i => Front.single _ (one x i)) (G.proj a) b
  have small : #(X × Iio h) < κ := by
    rw [mk_prod,lift_id,lift_id]
    exact mul_lt_of_lt s.reg.unct.le (sz.trans_le le) ((Index.small h).trans_le le)
  obtain ⟨u,f⟩ := s.reg.strict_bound small (fun z => e (z.1,z.2.val))
  have sub : Chain (fun i : Iio u => H i.val) := fun i j => ch i.val j.val
  obtain ⟨c,k,g,v⟩ := sub.lower s (Index.small u) l
  refine ⟨c,k,h,t,?_⟩
  intro x i m j y z w
  have hm : (H (e (x,i))).Meets (Settled (F x i)) := by
    have b' := meet (e (x,i))
    rw [eq] at b'
    exact b'
  obtain ⟨q,r,n⟩ := confirm (one x i) hm (v ⟨_,f (x,⟨i,m⟩)⟩) k z w (le_refl (G.proj y))
  exact d x i m j q (r.trans ((G.mono z).trans g)) n


end Ranked
end Continuum.Preparation.Batch
end

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


namespace Sheet
variable {a c : Sheet E D}


variable {U : Set (Sheet E D)} {d : Sheet E D}

variable {τ : Cardinal.{0}} {I : Type}

theorem Settings.points (s : Settings E τ) {ρ : Cardinal.{0}} (le : ρ ≤ κ)
    (cp : ClosurePoints ρ P) : ClosurePoints ρ (Sheet E D) :=
  s.fuses.points le cp

theorem Settings.current (s : Settings E τ) : ClosurePoints κ (Sheet E D) :=
  s.points le_rfl s.cp

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
