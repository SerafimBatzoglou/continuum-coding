import Continuum.OmegaTruth

/-! # Decomposition of the compiled pure-membership test with antichains of size at most κ -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}

namespace Compiled
open Assembly Hereditary Instance Addresses

abbrev base := bits.given (fun _ => O)
abbrev pres := base.bind id
abbrev data := pres.bind id
abbrev testRow := data.bind m

def o : base.Ref (fun _ => O) := ⟨none,fun _ => rfl⟩
def c : base.Ref (fun _ => M) := ⟨some Bit.m,fun _ => rfl⟩
def d : base.Ref (fun _ => K) := ⟨some Bit.k,fun _ => rfl⟩
def idx : base.Ref (fun γ => m γ.down) := ⟨some Bit.index,fun _ => rfl⟩

def present : Existential pres.Slot :=
  (Pattern.presentation (o.up id) (base.last id) (fun z => z.1.down) (idx.up id)).formula

def omitAt : Existential testRow.Slot :=
  (Block.omission (((o.up id).up id).up m) (((c.up id).up id).up m)
    (((d.up id).up id).up m) (((base.last id).up id).up m) ((pres.last id).up m)
    Prod.snd (data.last m)).formula

theorem shape : TestFormula.formula = .ex ((Existential.fromBounded (.omega none)).and
    (.ex (.ex ((present.rename some).and (.all (some (some c.slot)) omitAt))))) := rfl

def args (P : Type) [Preorder P] [Nonempty P] (i : Mu) :=
  bitArgs (ground P (ℵ₁ : Cardinal.{0}).ord) (ground P (ℵ_ 2).ord) (ground P (indexOrd i))

def env (i : Mu) (t : Obj P) : pres.Slot → Obj P :=
  add (add (args P i) (ground P Ordinal.omega0)) t

def inputs (i : Mu) (t s : Obj P) (δ : Mu) : testRow.Slot → Obj P :=
  add (add (env i t) s) (below P _ δ)

def body (P : Type) [Preorder P] [Nonempty P] (i : Mu) :=
  ⨆ t : Candidates (ℵ_ 2) P, ⨆ s : Candidates (ℵ_ 2) P,
    cert (ℵ_ 2) (env i t.val) present ⊓
      ⨅ δ, cert (ℵ_ 2) (inputs i t.val s.val δ) omitAt

theorem evaluate (cap : Collects (ℵ_ 2) P) (i : Mu) :
    cert (ℵ_ 2) (args P i) TestFormula.formula = body P i := by
  have inf := aleph0_le_aleph (2 : Ordinal.{0})
  have small : Packed (ℵ_ 2) (ground P Ordinal.omega0) :=
    Packed.ground_packed inf _ (Ordinal.card_omega0.le.trans inf)
  rw [shape,cert_select _ inf _ _ _ small]
  · rw [cert_ex _ inf,body]
    apply iSup_congr
    intro t
    rw [cert_ex _ inf]
    apply iSup_congr
    intro s
    rw [cert_and _ inf,cert_rename]
    apply congrArg (_ ⊓ ·)
    have m : Packed (ℵ_ 2) (ground P (ℵ₁ : Cardinal.{0}).ord) :=
      Packed.ground_packed inf _ (by rw [card_ord]; exact Packing.mk_le)
    exact cert_all_family (add (env i t.val) s.val) inf cap (some (some c.slot)) omitAt
      (below P (ℵ₁ : Cardinal.{0}).ord) (ground_eq ..) m
  · intro x
    rw [cert_fromBounded _ inf]
    exact truth_omega _ _ inf cap x.property

theorem at_height (cap : Collects (ℵ_ 2) P) {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) (i : Mu) :
    existsIn (args P i) TestFormula.uniform (hereditary χ) = body P i := by
  exact (uniform_at cap hχ i).trans ((cert_eq _ (aleph0_le_aleph _) cap _).trans (evaluate cap i))

end Compiled

end Continuum.SmallName
end
