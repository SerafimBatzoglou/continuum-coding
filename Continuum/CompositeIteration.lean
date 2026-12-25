import Continuum.ProductBases

/-! # Both inclusions for the complete tree iteration in the original ground -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}
variable {L : LabelsAt P V}

variable (E : LocalLevels B X Y R)
open Tags

variable [LinearOrder I] [WellFoundedLT I] {T : Trees (WithCohen B X) I}

theorem first_at_level (D : Plan T) (γ : Mu) (a : A.SplitOrder B) :
    D.levels.read γ (pull (Whole.head (splitLabels (tag B)) X I) (cone a)) =
      pull (compose D.initial (toA B X)) (cone a) := by
    apply (D.projection γ).determine
    intro p s g
    change ((D.projection γ).read _).atCond p ↔ _
    rw [(D.projection γ).test g]
    have eq : s.1 = p.val.base := g.1
    change (cone a).atCond (s.1.1.first) ↔ (cone a).atCond (p.val.base.1.first)
    rw [eq]

def totalLevels (D : Plan T) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (rel : (compose D.initial (toA B X)).QuotientCC ℵ₁) : LocalLevels B X I D.Cond where
  π := compose D.initial (toA B X)
  rel := rel
  cc := split_cc ch rel
  levels := onAll (D.levels)
  realize γ q _ _ := (D.levels).realize γ q
  fixes := first_at_level D

def fullLevels (D : Plan T) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (cc : D.initial.QuotientCC ℵ₁) : LocalLevels B X I D.Cond :=
  totalLevels D ch (compose_cc (product_quotient B X) cc)

theorem iteration_exact (D : Plan T) (rules : Fact3) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (cc : D.initial.QuotientCC ℵ₁) :
    let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
    ChainCondition (ℵ_ 2) D.Cond ∧ Uncollapsed D.Cond ∧ UniformAt B D.Cond := by
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  let lev := fullLevels D ch cc
  exact ⟨lev.cc,all_preserved ch lev.rel rules,lev.exact ch (compose D.initial (toQ B X))⟩

/-- A single splitting order and a single second-stage name work before the
choice of the Cohen coordinates, the ordinal length, either tree name or any
of the side names. The relative ccc is over the product. -/
theorem full_prescription (rules : Fact3) (B : Set Mu)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
    #(A.SplitOrder B) ≤ ℵ_ 2 ∧ ShortClosed ℵ₁ (A.SplitOrder B) ∧
    PairKnaster (ℵ_ 2) (A.SplitOrder B) ∧ Uncollapsed (A.SplitOrder B) ∧
    #(FinitePart (A.VertexSet B)) ≤ ℵ_ 2 ∧ knaster (splitLabels (tag B)) = ⊤ ∧
    #(CodingOrder B) ≤ ℵ_ 2 ∧ Uncollapsed (CodingOrder B) ∧ UniformAt B (CodingOrder B) ∧
    ∀ X : Type, Uncollapsed (WithCohen B X) ∧ UniformAt B (WithCohen B X) ∧
      ∀ (I : Type) [LinearOrder I] [WellFoundedLT I]
        (N : I → Bool → TreeInput (WithCohen B X))
        (choose : ∀ i : I, ∀ S : Rules (Nodes.numbered (number N)),
          Value (Iteration.Stage S (Iio i))),
        ∃ D : Plan (Nodes.numbered (number N)),
          (∀ i, D.sideBefore i = choose i (prior D.terms (Iio i))) ∧
          (∀ i, ∃ F : Map (Nodes.Step D i) (D.Prefix (Iic i)),
            ∃ G : Map (D.Prefix (Iic i)) (Nodes.Step D i),
              Function.LeftInverse G F ∧ Function.RightInverse G F) ∧
          (D.initial.QuotientCC ℵ₁ →
            ChainCondition (ℵ_ 2) D.Cond ∧ Uncollapsed D.Cond ∧ UniformAt B D.Cond) := by
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  obtain ⟨size,cl,k,u,sz,h,s,w,_⟩ := two_step rules B ch
  obtain ⟨bare,prod⟩ := combined_exact B ch
  refine ⟨size,cl,k,u,sz,h,s,w,bare,fun X =>
    ⟨all_preserved ch (product_quotient B X) rules,prod X,?_⟩⟩
  intro I _ _ N choose
  obtain ⟨D,eq⟩ := Plan.realize_sides choose
  refine ⟨D,eq,fun i => ?_,iteration_exact D rules ch⟩
  let F := (D.fromDecided i).hom.comp (Nodes.labels D i).hom
  let G := (Nodes.numbers D i).hom.comp (D.toDecided i).hom
  refine ⟨F,G,fun a => ?_,fun b => ?_⟩
  · change (Nodes.numbers D i).read ((D.toDecided i).read
      ((D.fromDecided i).read ((Nodes.labels D i).read a))) = _
    rw [D.read_step,Nodes.read_labels]
  · change (D.fromDecided i).read ((Nodes.labels D i).read
      ((Nodes.numbers D i).read ((D.toDecided i).read b))) = _
    rw [Nodes.read_numbers,D.read_decided]

end Continuum.Iteration.Prescribe
end
