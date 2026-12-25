import Continuum.Variants
import Continuum.GroundTest
import Continuum.BooleanEnumeration

/-! # The strict threshold with value zero for invalid codes (unified §3) -/

noncomputable section
namespace Continuum

open Cardinal Ordinal

namespace Test

/-- At the first level, the hypothesis may hold even if the relation
on the column intersection is ill-founded. -/
theorem positive_value {i : Mu} {z : Kappa → Mu → Mu} {x : Kappa → ColumnReal}
    (small : Limits.Few z)
    (displays : ∀ a b c, Distinct a b c → ¬ Free (Tags.G i) z a b c →
      ∃ h, SplitAt z a b c h ∧ value (B (x a) (x b) (x c)) = indexOrd h) : DraftE i := by
  refine ⟨Tags.rep i,x,Tags.represents i,?_⟩
  intro δ
  obtain ⟨color,hcol⟩ := Limits.colors z small δ
  refine ⟨color,excludes_mono (Tags.properG i) (Tags.avoid (Tags.represents i)) hcol ?_⟩
  intro a b c dist agree low
  by_contra nonfree
  obtain ⟨h,split,eq⟩ := displays a b c dist nonfree
  change value (B (x a) (x b) (x c)) < indexOrd δ at low
  rw [eq] at low
  exact split.2 (agree _ ((typein_lt_typein (LT.lt : Mu → Mu → Prop)).mp low))

end Test

namespace Language.TestFormula
open Hereditary Assembly

theorem uniform_value {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) (i : Mu) :
    uniform.inClass (Existential.embed hχ ∘ bitArgs M K (atMu i).val) ↔ Test.DraftE i :=
  (uniform_iff hχ i).trans (Test.draft_equivalence i).symm

theorem universe_value (i : Mu) :
    uniform.inV (Subtype.val ∘ bitArgs M K (atMu i).val) ↔ Test.DraftE i :=
  (uniform_inV i).trans (Test.draft_equivalence i).symm

end Language.TestFormula

namespace BooleanTest
open Value Test

variable {P : Type} [Preorder P] {p q : P} {r : ℕ → Value P}

theorem CodesAt.down {i : Mu} (a : CodesAt r i p) (l : q ≤ p) : CodesAt r i q := by
  obtain ⟨f,t,g,d,o⟩ := a
  exact ⟨f,fun x => Value.down _ l (t x),fun x y a b z m => g x y a b z (m.trans l),
    fun a z m => d a z (m.trans l),fun a b z m => o a b z (m.trans l)⟩

theorem CodesAt.unique {i j : Mu} (a : CodesAt r i p) (b : CodesAt r j p) : i = j :=
  (enumerates a).some.unique (enumerates b).some ⟨p,le_rfl,le_rfl⟩

/-- Dense local decisions, including the separate failure case.
A negative decision must exclude a code on every stronger cone. -/
def below (r : ℕ → Value P) (δ : Mu) : Value P :=
  close fun p => (∃ i, CodesAt r i p ∧ indexOrd i < indexOrd δ) ∨
    ((∀ q ≤ p, ¬ ∃ i, CodesAt r i q) ∧ 0 < indexOrd δ)

theorem below_eq (r : ℕ → Value P) (δ : Mu) :
    below r δ = Value.const P (0 < indexOrd δ) ⊓ low r δ := by
  apply Value.ext
  intro p
  constructor
  · intro h
    constructor
    · obtain ⟨q,_,(⟨i,_,l⟩|⟨_,l⟩)⟩ := h p le_rfl
      · exact lt_of_le_of_lt bot_le l
      · exact l
    · intro q l g
      obtain ⟨s,u,i,k,a⟩ := g q le_rfl
      obtain ⟨y,v,(⟨j,c,b⟩|⟨c,_⟩)⟩ := h s (u.trans l)
      · rw [c.unique (a.down v)] at b
        exact k.not_gt ((typein_lt_typein (LT.lt : Mu → Mu → Prop)).mp b)
      · exact c y le_rfl ⟨i,a.down v⟩
  · rintro ⟨z,h⟩ q l
    by_cases ex : ∃ s ≤ q, ∃ i, CodesAt r i s
    · obtain ⟨s,u,i,c⟩ := ex
      refine ⟨s,u,.inl ⟨i,c,(typein_lt_typein (LT.lt : Mu → Mu → Prop)).mpr ?_⟩⟩
      exact lt_of_not_ge fun k => h s (u.trans l) fun y v => ⟨y,le_rfl,i,k,c.down v⟩
    · exact ⟨q,le_rfl,.inr ⟨fun s m a => ex ⟨s,m,a⟩,z⟩⟩

theorem below_truth (r : RealCode) (δ : Mu) :
    (below (fun m => Value.const Unit (m ∈ r)) δ).atCond () ↔ value r < indexOrd δ := by
  rw [below_eq,inf_at,Truth.low_iff]
  constructor
  · rintro ⟨z,l⟩
    by_cases h : ∃ i, Codes r i
    · obtain ⟨i,a⟩ := h
      rw [a.value_eq]
      exact (typein_lt_typein (LT.lt : Mu → Mu → Prop)).mpr (a.low_iff.mp l)
    · rw [value,dite_eq_right h]
      exact z
  · exact fun b => ⟨lt_of_le_of_lt bot_le b,low_of_below b⟩

theorem grow {δ η : Mu} (l : indexOrd δ < indexOrd η) (r : ℕ → Value P) :
    low r δ ≤ below r η := by
  rw [below_eq]
  intro p h
  refine ⟨lt_of_le_of_lt bot_le l,?_⟩
  intro q u t
  apply h q u
  intro s v
  obtain ⟨y,d,i,m,g⟩ := t s v
  exact ⟨y,d,i,((typein_lt_typein (LT.lt : Mu → Mu → Prop)).mp l).le.trans m,g⟩

end BooleanTest
end Continuum
end
