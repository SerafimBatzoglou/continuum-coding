import Continuum.SheetLabels

/-! # Uniform agreement on the common support of a large family -/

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


open scoped Classical
variable {τ ν : Cardinal.{0}} {I J : Type}

variable {B : Catalog P κ τ} {inf : ℵ₀ ≤ τ} {succ : κ = Order.succ τ}

open Iteration.ListName (prod)

theorem keys (le : κ ≤ ν) (big : ℵ₀ ≤ ν) :
    #(Index κ × Index κ × Label κ) ≤ ν := by
  have sz := (mk_ord_toType κ).le.trans le
  exact prod big sz (prod big sz (prod big sz (prod big sz sz)))

/-- A common data value and matching slots on every intersection.
The same argument applies to visits in a table and rows of a tree. -/
theorem thin_slots {X K : Type} (inf : ℵ₀ ≤ τ) (succ : κ = Order.succ τ)
    (U : I → Set X) (sm : ∀ i, #(U i) < κ) (data : I → K) (size : #K ≤ ν)
    (pow : ν ^ τ ≤ ν) (le : κ ≤ ν) (big : ν < #I) :
    ∃ T : Set I, ν < #T ∧ ∀ i ∈ T, ∀ j ∈ T, data i = data j ∧
      ∀ b ∈ U i ∩ U j, slot inf _ (few succ (sm i)) b = slot inf _ (few succ (sm j)) b := by
  have lt : τ < κ := (Order.lt_succ τ).trans_eq succ.symm
  have hi := (inf.trans lt.le).trans le
  have reg : κ.IsRegular := succ.symm ▸ isRegular_succ inf
  have roots (u : Set X) (sz : #u ≤ ν) : #(Delta.Roots κ u) ≤ ν := by
    have sub : {s : Set X | s ⊆ u ∧ #s < κ} ⊆ {s | s ⊆ u ∧ #s ≤ τ} :=
      fun _ m => ⟨m.1,few succ m.2⟩
    exact (mk_le_mk_of_subset sub).trans ((mk_bounded_subset_le u _).trans
      ((power_le_power_right (max_le sz hi)).trans pow))
  obtain ⟨r,t,sys,sz⟩ := Delta.large_system_at reg le roots U
    big sm
  obtain ⟨a,ha⟩ : t.Nonempty := by
    by_contra! no
    simp [no] at sz
  have hr := few succ ((mk_le_mk_of_subset (sys.1 a ha)).trans_lt (sm a))
  let position (i : I) (b : r) := slot inf _ (few succ (sm i)) b.val
  have small : #(r → Index τ) ≤ ν := by
    rw [mk_arrow,lift_id,lift_id,show #(Index τ) = τ from mk_ord_toType _]
    exact ((power_le_power_right (lt.le.trans le)).trans
      (power_le_power_left (aleph0_pos.trans_le hi).ne' hr)).trans pow
  obtain ⟨u,sub,h,eq⟩ := Delta.thin hi t sz position small
  obtain ⟨v,d,e,g⟩ := Delta.thin hi u h data size
  refine ⟨v,e,fun i m j n => ⟨g i m j n,?_⟩⟩
  intro b w
  by_cases same : i = j
  · subst j
    rfl
  exact congrFun (eq i (d m) j (d n)) ⟨b,sys.2 i (sub (d m)) j (sub (d n)) same w⟩

theorem thin {f : I → Sheet E D} (all : ∀ i, ∃ k, Saved B inf succ (f i) k)
    (pow : ν ^ τ ≤ ν) (le : κ ≤ ν) (big : ν < #I) :
    ∃ T : Set I, ν < #T ∧ ∀ i ∈ T, ∀ j ∈ T, ∀ p ≤ (f i).first, p ≤ (f j).first →
      (f i).Matches (f j) p := by
  have hi := (inf.trans ((Order.le_succ τ).trans_eq succ.symm)).trans le
  choose k save using all
  obtain ⟨v,e,g⟩ := thin_slots inf succ (fun i => (f i).support) (fun i => (f i).small)
    (fun i => ((f i).height,(f i).limit,k i)) (keys le hi) pow le big
  refine ⟨v,e,fun i m j n => ?_⟩
  obtain ⟨eq,onRoot⟩ := g i m j n
  obtain ⟨len,lim,label⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  intro p l d'
  exact (save i).matches_at (label.symm ▸ save j) len lim onRoot l d'

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
