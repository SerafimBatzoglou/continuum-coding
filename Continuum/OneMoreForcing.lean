import Continuum.FurtherKnaster

/-! # A negative answer is destroyed by one further Knaster forcing -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Limits
open Cardinal Set Value SmallName SmallName.Coordinates
open BooleanTest.Game (pick_at)
variable {P R : Type} [Preorder P] [Preorder R] {p : P}

open Preparation Iteration.Prescribe BooleanTest SmallName.Compiled Language

variable {U I : Type} [PartialOrder U]

def meetsValue (D : I → Set U) (f : U → Value P) :=
  (⨅ a, ⨅ b, (f a ⊓ f b)ᶜ ⊔ ⨆ c : {x // x ≤ a ∧ x ≤ b}, f c.val) ⊓
    ⨅ i, ⨆ c : D i, f c.val

theorem meets_at (D : I → Set U) (f : U → Value P) :
    (meetsValue D f).atCond p ↔ MeetsAt p D f := by
  simp only [meetsValue,inf_at,all_at,imp_at,and_imp,some_at]
  constructor
  · rintro ⟨d,m⟩
    constructor
    · intro q l a b h k
      obtain ⟨r,e,c,z⟩ := d a b q l h k q le_rfl
      exact ⟨r,e,c.val,c.property.1,c.property.2,z⟩
    · intro q l i
      obtain ⟨r,e,c,z⟩ := m i q l
      exact ⟨r,e,c.val,c.property,z⟩
  · intro h
    constructor
    · intro a b q l u v r k
      obtain ⟨s,d,c,m,n,z⟩ := h.directed r (k.trans l) a b (Value.down _ k u) (Value.down _ k v)
      exact ⟨s,d,⟨c,m,n⟩,z⟩
    · intro i q l
      obtain ⟨r,e,c,d,z⟩ := h.meet q l i
      exact ⟨r,e,⟨c,d⟩,z⟩

def rightFilter (P : Type) [Preorder P] (c : U) : Value (P × U) :=
  close fun p => p.2 ≤ c

theorem right_meets (D : I → Set U) (d : ∀ i a, ∃ b ≤ a, b ∈ D i) (p : P × U) :
    MeetsAt p D (rightFilter P) := by
  constructor
  · intro q _ a b h k
    obtain ⟨r,l,u⟩ := h q le_rfl
    obtain ⟨s,e,v⟩ := k r l
    exact ⟨s,e.trans l,s.2,e.2.trans u,v,fun _ g => ⟨_,le_rfl,g.2⟩⟩
  · intro q _ i
    obtain ⟨b,l,c⟩ := d i q.2
    exact ⟨(q.1,b),⟨le_rfl,l⟩,b,c,fun _ g => ⟨_,le_rfl,g.2⟩⟩

variable [Nonempty P]

def coding (P : Type) [Preorder P] [Nonempty P] (U : Type) (sz : #U ≤ ℵ_ 2) :
    Coordinates P U :=
  let e := ((le_def _ _).mp (sz.trans_eq (show #Kappa = ℵ_ 2 from mk_ord_toType _).symm)).some
  ⟨fun i => (Full.vertices P).point (e i), fun {_ _ _} h =>
    e.injective ((Full.vertices P).apart h)⟩

theorem changes (rules : Fact3) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (ccc : CCC P)
    {B : Set Mu} (exactB : UniformAt B P) {i : Mu} (miss : i ∉ B) :
    (∀ χ : Cardinal.{0}, ℵ_ 3 ≤ χ →
      existsIn (args P i) TestFormula.uniform (hereditary χ) = ⊥) ∧
    ∃ (L : Set Kappa → RealCode) (size : #(Q L) ≤ ℵ_ 2),
      let A := coding P (Q L) size
      knasterValue A = ⊤ ∧ #Task ≤ ℵ_ 2 ∧ (∀ t a, ∃ b ≤ a, b ∈ demand L t) ∧
      A.existsRel (meetsValue (demand L)) = ⊥ ∧
      CCC (P × Q L) ∧ Uncollapsed (P × Q L) ∧
      ∀ χ : Cardinal.{0}, ℵ_ 3 ≤ χ →
        existsIn (args (P × Q L) i) TestFormula.uniform (hereditary χ) = ⊤ := by
  obtain ⟨z,inj,small⟩ := family ch
  let L := single z i
  have cc := ChainCondition.ccc_iff.mp
    ((PreservesCC.iff_product regular_mu (ChainCondition.ccc_iff.mpr ccc)).mp (stays_ccc ccc L))
  refine ⟨fun χ hχ => ?_,L,forcing_size _,knaster_forced ccc Q.pairKnaster _,
    task_bound,dense _,?_,cc,ccc_all rules cc,fun χ hχ => ?_⟩
  · rw [exactB χ hχ]
    exact bot_unique fun _ h => (miss h).elim
  · rw [existsRel_eq]
    apply bot_unique
    intro p h
    obtain ⟨q,_,f,a⟩ := (some_at ..).mp h p le_rfl
    have hit := meets_positive (i := i) inj small ((meets_at ..).mp a)
    rw [(uniform_iff ccc).mp exactB i] at hit
    exact (miss hit).elim
  · rw [test_eq cc hχ]
    exact top_unique fun p _ => meets_positive inj small (right_meets _ (dense L) p)

end Continuum.Limits
end
