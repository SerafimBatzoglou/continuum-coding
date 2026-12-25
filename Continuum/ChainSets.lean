import Continuum.SplitAssertion

/-! # Testing preservation against every set in the Boolean universe -/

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

/-- Name the elements of a checked domain by distinct ordinals. -/
def domain (P : Type) [Preorder P] [Nonempty P] (R : Type) : Coordinates P R :=
  let e := ((le_def _ _).mp (show #R ≤ #(Index (#R)) from (mk_ord_toType _).ge)).some
  ⟨fun i => slot P (e i), fun {_ _ _} h => e.injective (slot_eq h)⟩

variable [Preorder R]

def incompatibleList (f : Index ρ → R → Value P) :=
  ⨅ i, ⨅ j, ⨅ _ : i ≠ j, ⨅ x, ⨅ y,
    (f i x ⊓ f j y)ᶜ ⊔ Value.const P (Incompatible x y)

def bounded (f : Index ρ → R → Value P) :=
  ⨆ a, ⨅ i, ⨅ x, (f i x)ᶜ ⊔ Value.const P (i < a)

def chain (ρ : Cardinal.{0}) (P R : Type) [Preorder P] [Nonempty P] [Preorder R] :=
  ((Coordinates.ord P ρ.ord).binary (domain P R) fun f =>
    (incompatibleList f ⊓ (bounded f)ᶜ))ᶜ

theorem chain_iff : chain ρ P R = ⊤ ↔ PreservesCC ρ P R := by
  simp only [chain,Coordinates.binary_eq,compl_iSup,compl_inf,compl_compl]
  constructor
  · intro h p f a
    have t : (incompatibleList f).atCond p := by
      simp only [incompatibleList,all_at,imp_at,inf_at,and_imp]
      exact fun i j n x y q l => a q l i j n x y
    have b : ((incompatibleList f)ᶜ ⊔ bounded f).atCond p :=
      (all_at ..).mp (show (⨅ g : Index ρ → R → Value P,
        (incompatibleList g)ᶜ ⊔ bounded g).atCond p by rw [h]; trivial) f
    obtain ⟨q,l,i,u⟩ := (some_at ..).mp ((imp_at ..).mp b p le_rfl t) p le_rfl
    simp only [all_at,imp_at] at u
    exact ⟨q,l,i,fun r k j x => u j x r k⟩
  · intro h
    apply top_unique
    intro p _
    apply (all_at ..).mpr
    intro f
    apply (imp_at ..).mpr
    intro q l a
    apply Value.regular
    intro r k
    simp only [incompatibleList,all_at,imp_at,inf_at,and_imp] at a
    obtain ⟨s,d,i,b⟩ := h r f (fun v e j t n x y => a j t n x y v (e.trans k))
    refine ⟨s,d,pick_at i ?_⟩
    simp only [all_at,imp_at]
    exact fun j x v e => b v e j x


end Continuum.Preparation.Semantics
end
