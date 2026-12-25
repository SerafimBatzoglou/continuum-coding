import Continuum.CollectedPairs

/-! # Exact coding of the ordinal predicates of the generic forest -/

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
local notation "θ" => height m
local notation "ρ₀" => height (m+1)
local notation "μ₀" => height (m+2)
local notation "Trees" => Grove.Stage P θ ρ₀ (Index μ₀)
local notation "π₀" => Grove.Stage.prior P θ ρ₀ (Index μ₀)

theorem topBits_pull (π : Projection R P) (L : Index μ₀ → Levels P θ ρ₀) :
    topBits m (fun j => moveTree π (L j)) = fun b => pull π (topBits m L b) := by
  funext b
  by_cases h : ∃ t, predicate (m+1) t = b
  · obtain ⟨⟨j,k,u,v⟩,rfl⟩ := h
    rw [topBits_at,topBits_at,Grove.bits_project]
  simp only [topBits,Function.extend_apply' _ _ _ h]
  exact Value.ext fun _ => Iff.rfl

theorem read_predicate [Nonempty P] [Nonempty R] (a : AdjustedLevels P (m+1)) (cb : Jech32)
    {Z : Board (height (m+1)) P} {L : Index (height (m+2)) → Levels P (height m) (height (m+1))}
    (h : Records Z (topBits m L)) (π : Projection R P) (cp : ClosurePoints ρ₀ R)
    (j k u v x) :
    readValue (projectBoard π Z) (predicate (m+1) (j,k,u,v)) x =
      lit (bits (labels m) (moveTree π (L j)) k u v) x := by
  rw [a.exact_after cb le_rfl h π cp,topBits_at,Grove.bits_project]

theorem Iterated.predicates [Nonempty P] (it : Iterated (m+2) P) (cb : Jech32) (mc : Jech615) :
    ∃ (L : Index μ₀ → Levels Trees θ ρ₀) (R : Type) (_ : Preorder R) (_ : Nonempty R)
      (G : Ranked R Trees ρ₀) (Z : Board ρ₀ R),
      (∀ j, Grove.Stage.Displays j (L j)) ∧ G.Fuses (width m) ∧
      Function.Surjective G.proj ∧ DenseSize (width (m+2)) R ∧
      (compose G.toProjection π₀).QuotientCC μ₀ ∧ AdjustedLevels R (m+1) ∧
      (∀ j ≤ m+1, ClosurePoints (height (j+1)) R) ∧
      boolean_realize_sentence (_root_.V (Value R)) (arithmeticTo (m+1)) = ⊤ ∧
      Grove.ProductCC (fun j => moveTree G.toProjection (L j)) ∧
      Grove.NamedCC (fun j => moveTree G.toProjection (L j)) ∧
      Grove.Bounded θ R ∧
      (∀ j ≤ m, Pools R (height j) (width j) (height (j+1))) ∧
      (∀ j p, ¬ Nonempty (Grove.Branch (bits (labels m) (moveTree G.toProjection (L j))) p)) ∧
      (∀ j, Grove.Tree (moveTree G.toProjection (L j))) ∧
      (∀ j p, Grove.Proper (bits (labels m) (moveTree G.toProjection (L j))) p) ∧
      Records Z (topBits m (fun j => moveTree G.toProjection (L j))) ∧
      (∀ j k u v x, readValue Z (predicate (m+1) (j,k,u,v)) x =
        lit (bits (labels m) (moveTree G.toProjection (L j)) k u v) x) := by
  have s := Grove.adjusted it (show m ≤ m+2 by omega)
  have f := Grove.Stage.adjusted_fusion (I := Index μ₀) it (show m ≤ m+2 by omega)
  have ne : Nonempty Trees := by
    obtain ⟨t,_⟩ := Grove.Stage.onto (P := P) (I := Index μ₀) («θ» := θ) (height_reg m)
      (Classical.choice (inferInstance : Nonempty P))
    exact ⟨t⟩
  choose L disp using fun b : Index μ₀ => Grove.Stage.display s (height_reg m) b
  obtain ⟨R,ord,non,σ,Z,onto,den,cc,lvs,cp,arith,recs,read,⟨G,rfl,cl⟩,_⟩ :=
    it.top cb mc ((mk_ord_toType _).le.trans (height_le (m+2))) (topBits m L)
  have tu (j) := ((disp j).tree s f).move cl
  obtain ⟨prod,named,bd⟩ := Grove.adjusted_products it (show m ≤ m+2 by omega) disp cl
  refine ⟨L,R,ord,non,G,Z,disp,cl,onto,den,cc,lvs,cp,arith,prod,named,bd,
    Pools.after_table it (show m ≤ m+2 by omega) cl,?_,tu,
    fun j => (tu j).proper s.inf _,?_,?_⟩
  · rintro j p ⟨b⟩
    exact (prod.single s.inf j p).no_branch (tu j) s.inf (height_reg m) b
  · rw [topBits_pull]
    exact recs
  intro j k u v x
  rw [read,topBits_at,Grove.bits_project]

end Continuum.Preparation.Batch
end
