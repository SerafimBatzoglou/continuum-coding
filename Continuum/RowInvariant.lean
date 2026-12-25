import Continuum.LinkedRows

/-! # The induction invariant and the first two orders of each descent -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}


open Set

open Fol TableOrder
open Grove (Levels bits moveTree)
open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
variable {m : ℕ}

variable {k : ℕ}

open Iteration.Prescribe (compose_cc)

local notation "δ" => height i
local notation "θ" => height (i+1)
local notation "ρ₀" => height (i+2)
local notation "μ₀" => height (m+2)
local notation "λ₀" => width (m+2)

open Grove (Tree Sprout ProductCC)

namespace Rows
variable [Nonempty P] [Nonempty R] {t : Rows m P}

omit [Nonempty P] [Nonempty R] in
theorem chosen_pull (π : Projection R P) (h : i ≤ m) (B : Forest m i P) :
    chosen h (fun j => moveTree π (B j)) = fun b => pull π (chosen h B b) := by
  funext b
  by_cases e : ∃ t, between h t = b
  · obtain ⟨⟨j,a,u,v,x⟩,rfl⟩ := e
    rw [chosen_at,chosen_at,Grove.bits_project,Table.pull_lit]
  simp only [chosen,Function.extend_apply' _ _ _ e]
  exact Value.ext fun _ => Iff.rfl

structure Live (t : Rows m P) (k : ℕ) : Prop extends Linked t k where
  trees : ∀ b, Tree (t.B k b)
  cc : ProductCC (t.B k)

structure Done (t : Rows m P) (k : ℕ) : Prop extends Live t k where
  scope : Scope P m (k+1)
  previous : k < m → ∀ b, Tree (t.B (k+1) b)
  unused : ∀ (l : k < m) b p, (chosen l.le (t.B k) b)ᶜ.atCond p →
    Grove.SingleCC (t.B (k+1) b) p

theorem Live.move (h : Live t (i+1)) (s : Scope P m k) {G : Ranked R P (height (i+1))}
    (f : G.Fuses (width i)) (cc : G.toProjection.QuotientCC ρ₀)
    (c : ProductCC (fun b => moveTree G.toProjection (t.B (i+1) b))) :
    Live (t.move G.toProjection) (i+1) :=
  ⟨h.toLinked.move s cc,fun b => (h.trees b).short_lift (Grove.read_lists f),c⟩

theorem Done.table (h : Done t (i+1)) (cb : Jech32) (mc : Jech615) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R) (r : Rows m R) (Z : Board θ R),
      Scope R m (i+1) ∧ Live r (i+1) ∧ Records Z (lowerBits i (r.Z (i+1))) := by
  obtain ⟨R,ord,ne,G,Z,f,_,s,cc,recs,prod⟩ :=
    h.scope.lower_table (Nat.le_succ (i+1)) cb mc (lowerBits i (t.Z (i+1)))
  refine ⟨R,ord,ne,t.move G.toProjection,Z,s,h.toLive.move h.scope f cc (prod _ _ h.cc),?_⟩
  simp only [Rows.move,lowerBits_pull]
  exact recs

theorem Live.forest (h : Live t (i+1)) (s : Scope P m (i+1))
    {Z : Board (height (i+1)) P} (d : Records Z (lowerBits i (t.Z (i+1)))) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R) (r : Rows m R) (Y : Board θ R) (B : Forest m i R),
      Scope R m (i+1) ∧ Live r (i+1) ∧ Records Y (lowerBits i (r.Z (i+1))) ∧
      (∀ b, Tree (B b)) ∧ ProductCC B := by
  let S := Grove.Stage P δ θ (Index μ₀)
  let G := Grove.Stage.ranked P δ θ (Index μ₀)
  obtain ⟨a,_⟩ := Grove.Stage.onto (P := P) (I := Index μ₀) («θ» := δ) (height_reg i)
    (Classical.choice (inferInstance : Nonempty P))
  have ne : Nonempty S := ⟨a⟩
  obtain ⟨f,z,c,prod,B,_,g,w⟩ := s.lower_forest (I := Index μ₀) (i := i) le_rfl
    ((mk_ord_toType _).le.trans (height_le _))
  refine ⟨S,_,ne,t.move G.toProjection,projectBoard G.toProjection Z,B,z,
    h.move s f c (prod _ _ h.cc),?_,g,w⟩
  simp only [Rows.move,lowerBits_pull]
  exact d.lift _

end Rows

end Continuum.Preparation.Batch
end
