import Continuum.RowInvariant

/-! # Simultaneous branch selection and exactness at the new row -/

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
theorem pull_neg (π : Projection R P) (v : Value P) : pull π vᶜ = (pull π v)ᶜ :=
  Table.pull_lit π v false

theorem Live.select (h : Live t (i+1)) (l : i < m) (s : Scope P m (i+1))
    {Z : Board (height (i+1)) P} (d : Records Z (lowerBits i (t.Z (i+1))))
    {B : Forest m i P} (g : ∀ b, Tree (B b)) (c : ProductCC B) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R) (r : Rows m R), Done r i := by
  let C := chosen l.le B
  let S := Sprout (t.B (i+1)) C
  let G := Sprout.ranked (t.B (i+1)) C
  let π := G.toProjection
  obtain ⟨onto,f,z,cc,_,upper,br,prod⟩ := s.pick (i := i) le_rfl
    ((mk_ord_toType _).le.trans (height_le _)) h.trees h.cc C
  obtain ⟨a,_⟩ := onto (Classical.choice (inferInstance : Nonempty P))
  have ne : Nonempty S := ⟨a⟩
  let Y := projectBoard π Z
  let F : Forest m i S := fun b => moveTree π (B b)
  have tr (b) : Tree (F b) := (g b).move f
  have table : Records Y (lowerBits i ((t.move π).Z (i+1))) := by
    simp only [Rows.move,lowerBits_pull]
    exact d.lift π
  have pair (b a u v x) : Grove.Exact ((t.move π).B (i+1) (between l.le (b,a,u,v,x)))
      (lit (bits (labels i) (F b) a u v) x) := by
    apply (Grove.Exact.iff_branch (labels (i+1))).mpr
    intro p
    have e := br (between l.le (b,a,u,v,x)) p
    simp only [C,chosen_at] at e
    simp only [F,Grove.bits_project,← Table.pull_lit]
    exact e
  have old : Linked (t.move π) (i+1) := h.toLinked.move s cc
  have link := old.insert l Y F table (fun b => (tr b).proper (s.pool i (by omega)).reg.aleph0_le _) pair
  refine ⟨S,_,ne,(t.move π).insert i Y F,⟨link,?_,?_⟩,z,?_,?_⟩
  · simpa only [Rows.insert,Function.update_self] using tr
  · simpa only [Rows.insert,Function.update_self] using prod _ _ c
  · intro _
    simp only [Rows.insert,Function.update_of_ne (Nat.succ_ne_self _)]
    exact upper
  intro w b p no
  simp only [Rows.insert,Function.update_self,F,chosen_pull,← pull_neg] at no
  simp only [Rows.insert,Function.update_of_ne (Nat.succ_ne_self _)]
  exact Grove.Sprout.unused (C := C) (s.pool (i+1) (by omega)) h.trees h.cc
    (Grove.read_lists f) no



theorem Done.descend (h : Done t (i+1)) (cb : Jech32) (mc : Jech615) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R) (r : Rows m R), Done r i := by
  have l := h.scope.cut
  obtain ⟨Q,_,_,u,Y,s,a,d⟩ := h.table cb mc
  obtain ⟨T,_,_,v,Z,B,z,b,e,g,c⟩ := a.forest s d
  exact b.select (by omega) z e g c

end Rows

end Continuum.Preparation.Batch
end
