import Continuum.RelativeChain

/-! # The product with Cohen forcing and the case without extra coordinates -/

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

theorem drop_factor {T : Type} [Preorder T] {ρ : Projection T P}
    (cc : ρ.QuotientCC ℵ₁) (f : T → R) (mono : Monotone f)
    (onto : Function.Surjective f) (eq : ∀ x, π.proj (f x) = ρ.proj x) :
    π.QuotientCC ℵ₁ := by
  intro p F active bad
  obtain ⟨q,d,k,cap⟩ := cc p (fun i x => F i (f x)) (by
    intro r l i x m
    rw [← eq]
    exact active _ l i _ m) (by
    intro r l i j n x y a b z u v
    rw [← eq]
    exact bad r l i j n _ _ a b _ (mono u) (mono v))
  refine ⟨q,d,k,?_⟩
  intro r l i x
  obtain ⟨y,rfl⟩ := onto x
  exact cap r l i y

abbrev WithCohen (B : Set Mu) (X : Type) := CodingOrder B × Cohen X Bool

def toQ (B : Set Mu) (X : Type) : Projection (WithCohen B X) (CodingOrder B) where
  proj := Prod.fst
  mono _ _ h := h.1
  lift r s l := ⟨(s,r.2),⟨l,le_rfl⟩,le_rfl⟩

def toA (B : Set Mu) (X : Type) : Projection (WithCohen B X) (A.SplitOrder B) :=
  compose (toQ B X) (Combined.prior _)

theorem product_quotient (B : Set Mu) (X : Type) : (toA B X).QuotientCC ℵ₁ :=
  drop_factor (Whole.quotient (X := X) (Y := Empty) (splitLabels (tag B)) A.shortClosed)
    Prod.fst (fun _ _ h => h.1) (fun x => ⟨(x,⊤),rfl⟩) (fun _ => rfl)

theorem split_cc (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    {π : Projection R (A.SplitOrder B)} (rel : π.QuotientCC ℵ₁) : ChainCondition (ℵ_ 2) R :=
  lift_large_cc rel (cc_of_knaster regular_kappa.unct.le (A.pairKnaster ch))
    ⟨A.make ∅ countable_empty (fun _ => Labels.zero), fun _ => ⟨empty_subset _,fun _ h => h.elim⟩⟩

theorem all_preserved [Nonempty R] (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    {π : Projection R (A.SplitOrder B)} (rel : π.QuotientCC ℵ₁) (rules : Fact3) :
    Uncollapsed R := by
  intro κ k
  have l := succ_aleph0.ge.trans (Order.succ_le_iff.mpr k)
  rcases l.eq_or_lt with rfl|lt
  · exact closed_quotient_preserves regular_mu π A.shortClosed rel
  · exact rules.chain _ regular_kappa _ (split_cc ch rel) κ
      (succ_mu.ge.trans (Order.succ_le_iff.mpr lt))

def trivialLevels {T : Type} [Preorder T] (e : R ≃o T) : Levels T R where
  read _ := {
    toFun b := pull ⟨e,e.monotone,fun _ x l => ⟨e.symm x,e.symm_apply_le.mpr l,(e.apply_symm_apply _).le⟩⟩ b
    map_sInf' S := by
      rw [sInf_eq_iInf',pull_meet,sInf_image,iInf_subtype]
    map_sSup' S := by
      rw [sSup_eq_iSup',pull_join,sSup_image,iSup_subtype] }
  faithful _ a b eq := Value.ext fun t => by
    obtain ⟨r,rfl⟩ := e.surjective t
    exact Iff.of_eq (congrArg (fun x : Value R => x.atCond r) eq)
  eventual p := ⟨Labels.zero,fun _ _ => ⟨cone (e p),Value.ext fun q => by
    change (cone (e p)).atCond (e q) ↔ _
    exact ⟨fun h r l => by
      obtain ⟨t,k,m⟩ := h _ (e.monotone l)
      exact ⟨e.symm t,e.symm_apply_le.mpr k,e.symm_apply_le.mpr m⟩,
      fun h t l => by
        obtain ⟨r,k,m⟩ := h _ (e.symm_apply_le.mpr l)
        exact ⟨_,e.le_symm_apply.mp k,e.monotone m⟩⟩⟩⟩



def padEmpty (R C : Type) [Preorder R] : R ≃o R × Cohen Empty C where
  toFun p := (p,⊤)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Cohen.ext (funext fun x => nomatch x))
  map_rel_iff' := by
    intro a b
    exact ⟨fun h => h.1,fun h => ⟨h,le_rfl⟩⟩

def baseLevels (B : Set Mu) (X : Type) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    LocalLevels B X Empty (WithCohen B X) where
  π := toA B X
  cc := split_cc ch (product_quotient B X)
  rel := product_quotient B X
  levels := onAll (trivialLevels (padEmpty _ ℕ))
  realize γ q _ _ := by
    refine ⟨q.1,?_⟩
    change (cone q).atCond (q.1,⊤)
    exact le_cone.mp (cone_below ⟨le_rfl,fun z => z.elim⟩)
  fixes _ _ := Value.ext fun _ => Iff.rfl

def singleLevels (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    LocalLevels B Empty Empty (CodingOrder B) where
  π := Combined.prior _
  cc := Combined.cc _ (A.pairKnaster ch)
  rel := Combined.quotient _ A.shortClosed
  levels := onAll (trivialLevels ((padEmpty _ Bool).trans (padEmpty _ ℕ)))
  realize γ q _ _ := by
    refine ⟨q.1.1,?_⟩
    change (cone q).atCond ((q.1.1,⊤),⊤)
    exact le_cone.mp (cone_below ⟨⟨le_rfl,fun z => z.elim⟩,fun z => z.elim⟩)
  fixes _ _ := Value.ext fun _ => Iff.rfl

theorem combined_exact (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
    UniformAt B (CodingOrder B) ∧ ∀ X : Type, UniformAt B (WithCohen B X) := by
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  exact ⟨(singleLevels B ch).exact ch (Projection.id _),
    fun X => (baseLevels B X ch).exact ch (toQ B X)⟩

end Continuum.Iteration.Prescribe
end
