import Continuum.TraceProducts

/-! # The actual lower tree and table forcings admit traces over the higher forest -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

variable {R : Type} [Preorder R] {π : Projection R P} {β : Cardinal.{0}}

open TableOrder

namespace Grove.Stage
open TableOrder.Sheet (Catalog Complete)

theorem traces {δ : Cardinal.{0}} {C : Catalog P θ β} (all : TableOrder.Sheet.Complete C)
    (inf : ℵ₀ ≤ β) (le : δ ≤ β) (succ : θ = Order.succ β)
    (high : θ ≤ τ) (pow : τ ^ β ≤ τ) :
    Nonempty (Traces (prior P δ θ I) θ τ (I × Index δ)) := by
  have reg : RegularHeight θ := by
    rw [succ]
    exact ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  have sz := (mk_ord_toType _).le.trans high
  refine Traces.make inf succ high pow (Iteration.ListName.prod (reg.unct.le.trans high) sz sz)
    rows (fun x => (small_rows inf le succ x).trans_lt ((Order.lt_succ _).trans_eq succ.symm))
    (row inf le succ) (fun x k => x.height = k.1 ∧ Saved C inf le succ x k.2) ?_ ?_
  · intro x
    obtain ⟨y,l,k,h⟩ := save all inf le succ x
    exact ⟨y,l,(_,k),rfl,h⟩
  rintro x y k ⟨a,b⟩ ⟨d,e⟩ w
  have ht := a.trans d.symm
  exact join reg ht (fun _ => b.same e ht w)

end Grove.Stage

namespace TableOrder.Sheet
variable [Nonempty P] {μ : Cardinal.{0}} {E : Books θ μ P} {D : Address θ μ → Value P}

theorem traces {B : Catalog P θ β} (all : Complete B) (s : Settings E β)
    (le : θ ≤ τ) (pow : τ ^ β ≤ τ) :
    Nonempty (Traces (prior E D) θ τ (Address θ μ)) := by
  refine Traces.make s.inf s.succ le pow (keys le (s.reg.unct.le.trans le))
    support small (fun x => slot s.inf _ (few s.succ x.small))
    (fun x k => x.height = k.1 ∧ x.limit = k.2.1 ∧ Saved B s.inf s.succ x k.2.2) ?_ ?_
  · intro x
    obtain ⟨y,l,k,h⟩ := save all s.inf s.succ x
    exact ⟨y,l,(_,_,k),rfl,rfl,h⟩
  rintro x y k ⟨a,b,c⟩ ⟨d,e,f⟩ w
  exact join s.reg s.cp s.bij (fun _ => c.matches_at f (a.trans d.symm) (b.trans e.symm) w)

end TableOrder.Sheet

end Continuum.Preparation.Batch
end
