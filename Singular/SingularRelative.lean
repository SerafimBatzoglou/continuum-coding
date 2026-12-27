import SingularIteration
/-! The right adjoint of the complete embedding computes the Boolean value
in the base that a total event holds throughout the quotient. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Factors
open Continuum SmallName Internal Value SingularProduct Cardinal Language Fol
open BooleanTest (pull)
variable {P R : Type} [Preorder P] [Preorder R] (π : Projection P R)

def throughout (x : Value P) : Value R where
  atCond q := ∀ p, π.proj p ≤ q → x.atCond p
  down := fun k t p l => t p (l.trans k)
  regular := by
    intro q h p l
    apply x.regular
    intro t k
    obtain ⟨s,b,f⟩ := h _ ((π.mono k).trans l)
    obtain ⟨u,i,a⟩ := π.lift t s b
    exact ⟨u,i,f u a⟩

theorem adjunction (x : Value P) (y : Value R) :
    y ≤ throughout π x ↔ pull π y ≤ x :=
  ⟨fun h p m => h (π.proj p) m p le_rfl,
    fun h _ m p l => h p (y.down l m)⟩

theorem top_iff (x : Value P) : throughout π x = ⊤ ↔ x = ⊤ := by
  constructor
  · intro h
    exact top_unique ((adjunction π x ⊤).mp h.ge)
  · intro h
    exact top_unique ((adjunction π x ⊤).mpr (le_top.trans_eq h.symm))

theorem reflected (d : DenseImage π) (x y : Value R) :
    pull π x ≤ pull π y ↔ x ≤ y := by
  refine ⟨fun h q m => y.regular ?_,fun h p => h (π.proj p)⟩
  intro r k
  obtain ⟨p,l⟩ := d r
  exact ⟨_,l,h p (x.down (l.trans k) m)⟩

theorem belowBase (x : Value P) (q : R) :
    (throughout π x).atCond q ↔ pull π (cone q) ≤ x := by
  rw [← le_cone,adjunction]

variable [Nonempty R] {μ : Cardinal.{0}} (e : P ↪ Continuum.Index μ)

theorem atStep (x : Value P) (q : R) :
    (throughout π x).atCond q ↔ ∀ s : Step π e, s.base ≤ q →
      ∀ p, embed π e p ≤ s → x.atCond p :=
  ⟨fun h _ l p k => h p (k.1.trans l),fun h p l => h (embed π e p) l p le_rfl⟩

theorem hitStep (x : Value P) (q : R) :
    (throughout π x).atCond q ↔ ∀ s : Step π e, s.base ≤ q →
      ∃ p, embed π e p ≤ s ∧ x.atCond p := by
  constructor
  · intro h s l
    obtain ⟨p,k⟩ := embed_dense π e s
    exact ⟨_,k,(atStep π e x q).mp h s l p k⟩
  · intro h p l
    apply x.regular
    intro r k
    obtain ⟨t,m,n⟩ := h (embed π e r) ((π.mono k).trans l)
    exact ⟨_,(embed_le π e ..).mp m,n⟩

variable [Nonempty P]
def finalTruth (f : Fol.sentence L_ZFC) :=
  throughout π (boolean_realize_sentence (_root_.V (Value P)) f)

omit [Nonempty R] in
theorem final_top (f : Fol.sentence L_ZFC) :
    finalTruth π f = ⊤ ↔ boolean_realize_sentence (_root_.V (Value P)) f = ⊤ := top_iff π _

end Singular.Factors
end
