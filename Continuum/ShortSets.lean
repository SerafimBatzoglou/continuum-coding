import Continuum.InventorySets

/-! # All names for the short lists used in a tree product -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Semantics
open Cardinal Set Value SmallName SmallName.Internal LevelTree
open BooleanTest.Game (pick_at)
open BooleanTest.Truth (join)
open FiniteHeight (base Points)
open FiniteHeight.Tower (Row Tab Tree regular choices)
open FiniteHeight.Tower.Eval (Cells checkTab)
variable {P : Type} [Preorder P] [Nonempty P] {p : P}
    {κ θ ρ : Cardinal.{0}} {m i : ℕ} {I R : Type}

/-- A name for a total relation has an old choice function locally.
For single-valued relations this says the whole named tuple is old. -/
def oldChoices (P : Type) [Preorder P] [Nonempty P] (K R : Type) :=
  ((domain P K).binary (domain P R) fun f =>
    (⨅ i, ⨆ r, f i r) ⊓ (⨆ g : K → R, ⨅ i, f i (g i))ᶜ)ᶜ

theorem choices_iff {K : Type} : oldChoices P K R = ⊤ ↔
    ∀ f : K → R → Value P, ∀ p, (∀ i, (⨆ r, f i r).atCond p) →
      ∃ q ≤ p, ∃ g : K → R, ∀ i, (f i (g i)).atCond q := by
  rw [oldChoices,Coordinates.binary_eq,compl_iSup,forall_top]
  simp only [compl_inf,compl_compl]
  constructor
  · intro h f p a
    have b := (imp_at ..).mp (show ((⨅ i, ⨆ r, f i r)ᶜ ⊔
      (⨆ g : K → R, ⨅ i, f i (g i))).atCond p by rw [h f]; trivial) p le_rfl ((all_at ..).mpr a)
    obtain ⟨q,k,g,c⟩ := (some_at ..).mp b p le_rfl
    exact ⟨q,k,g,(all_at ..).mp c⟩
  · intro h f
    apply top_unique
    intro p _
    apply (imp_at ..).mpr
    intro q _ a
    apply (some_at ..).mpr
    intro r k
    obtain ⟨s,l,g,b⟩ := h f r ((all_at ..).mp (Value.down _ k a))
    exact ⟨s,l,g,(all_at ..).mpr b⟩

theorem lists_unit (θ : Cardinal.{0}) : ListsAt θ Unit := by
  intro K V _ X p a
  cases p
  choose x b using fun k => (join _).mp (a k)
  exact ⟨(),le_rfl,x,b⟩

/-- Every smaller ordinal, including zero, is an available length.
Only the old indices and node sets are needed for the codomain. -/
def short (P : Type) [Preorder P] [Nonempty P] (θ : Cardinal.{0}) (R : Type) :=
  ⨅ a : Index θ, oldChoices P (Iio a) R

theorem old_of_lists (h : ListsAt θ P) (R : Type) : short P θ R = ⊤ := by
  rw [short,forall_top]
  exact fun a => choices_iff.mpr (h (V := fun _ => R) (Index.small a))

theorem domain_length {K : Type} (size : #K < θ) : ∃ a : Index θ, Nonempty (K ≃ Iio a) := by
  let a := Index.ofOrd _ (show (#K).ord < θ.ord from ord_lt_ord.mpr size)
  refine ⟨a,Cardinal.eq.mp ?_⟩
  have e : Index.rank a = (#K).ord := Index.rank_ofOrd _
  rw [← Index.rank_card,e,card_ord]



theorem all_choices (h : short P θ R = ⊤) {K : Type} (size : #K < θ) :
    oldChoices P K R = ⊤ := by
  obtain ⟨a,⟨e⟩⟩ := domain_length size
  rw [short,forall_top] at h
  apply choices_iff.mpr
  intro f p total
  obtain ⟨q,l,g,b⟩ := choices_iff.mp (h a) (fun j => f (e.symm j)) p (fun j => total _)
  exact ⟨q,l,g ∘ e,fun i => by simpa only [Function.comp_apply,e.symm_apply_apply] using b (e i)⟩

/-- Once the indices are chosen, new members of the full product can
be tested by a single checked tuple on a stronger cone. -/
theorem decide_tuple {K : Type} {X : K → Type}
    (h : short P θ (Σ k, X k) = ⊤) (size : #K < θ) (f : ∀ k, X k → Value P)
    (total : ∀ k, (⨆ x, f k x).atCond p) :
    ∃ q ≤ p, ∃ g : ∀ k, X k, ∀ k, (f k (g k)).atCond q := by
  classical
  let G (k : K) (y : Σ k, X k) : Value P :=
    if e : y.fst = k then f k (e ▸ y.snd) else ⊥
  have t (k : K) : (⨆ y, G k y).atCond p := by
    apply le_cone.mp
    apply (le_cone.mpr (total k)).trans
    apply iSup_le
    intro x
    apply le_iSup_of_le (⟨k,x⟩ : Σ k, X k)
    simp [G]
  obtain ⟨q,l,g,u⟩ := choices_iff.mp (all_choices h size) G p t
  have hit (k : K) : ∃ x, (f k x).atCond q := by
    have a := u k
    unfold G at a
    split at a
    · exact ⟨_,a⟩
    · exact False.elim a
  choose x b using hit
  exact ⟨q,l,x,b⟩


end Continuum.Preparation.Semantics
end
