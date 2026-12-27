import SingularInnerEval
/-! The relative-constructibility obstruction from a measurable.
The outside reflection statement is the needed fragment of Martin 3.4.18–20,
for all bounded matrices. The bound on level members is the ordinary
constructible hierarchy bound. No real or covering conclusion is assumed. -/
noncomputable section
namespace Singular.Obstructions
open Continuum Language Godel Cardinal Inner Ordinal SingularHeight
variable {κ δ : Cardinal.{0}} {M : Z → Prop} {A D N : Z}

def Measurable (δ : Cardinal.{0}) :=
  ℵ₀ < δ ∧ ∃ U : Ultrafilter (Continuum.Index δ),
    (∀ x, ({x} : Set (Continuum.Index δ)) ∉ U) ∧
    ∀ {I : Type}, #I < δ → ∀ f : I → Set (Continuum.Index δ),
      (∀ i, f i ∈ U) → (⋂ i, f i) ∈ U

def Reflects (M : Z → Prop) (N : Z) :=
  ∀ x ∈ N, ∀ p : Language.Matrix Slot,
    (∃ y, M y ∧ ∀ z, M z → p.eval belongs (slots x y z x)) →
    ∃ y ∈ N, ∀ z, M z → p.eval belongs (slots x y z x)

/-- The small level and the fragment of elementarity used below.
The bound applies to members of the level, not to the entire level. -/
def Martin :=
  ∀ δ : Cardinal.{0}, Measurable δ → ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → κ < δ →
    ∀ A : Z, A ⊆ κ.ord.toZFSet → ∀ η : Cardinal.{0}, κ < η →
    ∃ N : Z, N.IsTransitive ∧ κ.ord.toZFSet ∈ N ∧
      (∀ x ∈ N, ClassOf A x ∧ x.card < η) ∧ Reflects (ClassOf A) N

def powerTest : Language.Matrix Slot :=
  equivM (.mem Slot.x Slot.b) (Language.Matrix.subset Slot.x Slot.k)

theorem powerExact (x y z : Z) :
    powerTest.eval belongs (slots x y z x) ↔ (z ∈ y ↔ z ⊆ x) := by
  rw [powerTest,evalEquiv,Language.Matrix.eval_mem,Language.Matrix.eval_subset]
  rfl

theorem smallPower (m : InnerZF M) (h : M D) (g : D ∈ N) (e : Reflects M N)
    (all : ∀ t : Z, t ⊆ D → M t) : ∃ B ∈ N, D.powerset ⊆ B := by
  obtain ⟨P,p,l⟩ := m.power D h
  obtain ⟨B,w,b⟩ := e D g powerTest ⟨P,p,fun z t => (powerExact ..).mpr (l z t)⟩
  refine ⟨B,w,?_⟩
  intro t k
  have a := ZFSet.mem_powerset.mp k
  exact ((powerExact ..).mp (b t (all t a))).mpr a

theorem omission (j : ModelTheorem) (r : Martin)
    (inf : ℵ₀ ≤ κ) (h : Measurable δ) (l : κ < δ) (a : A ⊆ κ.ord.toZFSet) :
    ∃ t : Z, t ⊆ κ.ord.toZFSet ∧ ¬ ClassOf A t := by
  by_contra! all
  obtain ⟨N,_,g,z,e⟩ := r δ h κ inf l A a (Order.succ κ) (Order.lt_succ _)
  obtain ⟨B,w,b⟩ := smallPower (j A (criteria _)) (z _ g).1 g e all
  have le := (ZFSet.card_mono b).trans (Order.lt_succ_iff.mp (z _ w).2)
  rw [ZFSet.card_powerset,card_toZFSet,card_ord] at le
  exact (cantor _).not_ge le

theorem noSentence (j : ModelTheorem) (r : Martin) (h : Measurable δ) (l : K < δ)
    (Q : Read.Queries) :
    ¬ (Recipe.sentence Q).holds (Rel (Height.At (ℵ_ (ω+1)))) := by
  intro ok
  obtain ⟨_,A,a,_,b⟩ := Recipe.consequence _ ok
  have subA := ((Read.works Q _).mp a).1.1
  obtain ⟨t,g,c⟩ := omission j r (aleph0_le_aleph _) h l subA
  exact c (covered j (b ⟨t,sub g top.property⟩))

theorem noTau (j : ModelTheorem) (r : Martin) (h : Measurable δ) (l : K < δ) :
    ¬ tau.holds (Rel (Height.At (ℵ_ (ω+1)))) :=
  noSentence j r h l Rows.queries

end Singular.Obstructions
end
