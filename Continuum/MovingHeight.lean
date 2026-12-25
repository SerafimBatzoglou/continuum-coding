import Continuum.FirstStageLengths

/-! # Uniformity for a height and an index given by arbitrary names -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName SmallName.Internal SmallName.Compiled bSet Language
open Assembly BooleanTest BooleanTest.Game
variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {B : Set Mu} {x y χ : Obj P}


abbrev muSet (P : Type) [Preorder P] [Nonempty P] := ground P (ℵ₁ : Cardinal.{0}).ord
abbrev kSet (P : Type) [Preorder P] [Nonempty P] := ground P (ℵ_ 2).ord

/-- For an ordinal χ, the objects with a transitive cover of size
bounded by some ordinal in χ, all evaluated on names. -/
def atCut (χ x : Obj P) := ⨆ a : Obj P, a ∈ᴮ χ ⊓ small x a

def testAtCut (χ x : Obj P) :=
  existsIn (bitArgs (muSet P) (kSet P) x) TestFormula.uniform (atCut χ)

theorem move_index (e : (x =ᴮ y).atCond p) (h : (testAtCut χ x).atCond p) :
    (testAtCut χ y).atCond p := by
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,d,w,a,t⟩ := (some_at ..).mp h q l
  refine ⟨r,d,w,a,truth_subst _ t ?_⟩
  rintro (_|(_|_|_))
  · exact eq_refl _ _
  · exact eq_refl _ _
  · exact eq_refl _ _
  · exact Value.down _ (d.trans l) e

theorem at_slot (cap : Collects (ℵ_ 2) P) (i : Mu)
    (hχ : (kSet P ∈ᴮ χ).atCond p) :
    (testAtCut χ (slot P i)).atCond p ↔ (BooleanTest.Eval.ordinalTest P i).atCond p := by
  have e : slot P i = ground P (indexOrd i) := mu_slot P i
  rw [e]
  change (existsIn (args P i) TestFormula.uniform (atCut χ)).atCond p ↔ _
  constructor
  · intro h
    rw [← test_in_V_of_bound cap i]
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,d,w,_,t⟩ := (some_at ..).mp h q l
    exact ⟨r,d,w,trivial,t⟩
  · intro h
    let D := fun w : Obj P => small w (kSet P)
    have all (w : Obj P) (hw : Packed (ℵ_ 2) w) : D w = ⊤ := by
      unfold D kSet
      rw [small_eq Packing.bk cap]
      exact top_unique fun q _ => hw.in_domain Packing.bk cap le_rfl q
    have eq : existsIn (args P i) TestFormula.uniform D = BooleanTest.Eval.ordinalTest P i :=
      (guard_in (args P i) TestFormula.formula Bit.k rfl Packing.bk cap _ all).trans
        ((cert_eq _ Packing.bk cap _).trans
          ((Compiled.evaluate cap i).trans ((body_eq cap i).trans (Game.test_value cap i))))
    rw [← eq] at h
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,d,w,a,t⟩ := (some_at ..).mp h q l
    exact ⟨r,d,w,pick_at (kSet P) ⟨Value.down _ (d.trans l) hχ,a⟩,t⟩



def namedSet (P : Type) [Preorder P] [Nonempty P] (B : Set Mu) :=
  family fun i : B => slot P i.val

theorem slot_in (i : Mu) (B : Set Mu) (p : P) :
    (slot P i ∈ᴮ namedSet P B).atCond p ↔ i ∈ B := by
  rw [namedSet,family_mem]
  constructor
  · intro h
    obtain ⟨_,_,j,e⟩ := h p le_rfl
    exact (slot_eq e).symm ▸ j.property
  · exact fun h q _ => ⟨q,le_rfl,⟨i,h⟩,eq_refl _ _⟩

theorem named_index (h : (x ∈ᴮ muSet P).atCond p) :
    dense p fun q => ∃ i : Mu, (x =ᴮ slot P i).atCond q := by
  rw [muSet,SmallName.slots] at h
  exact (family_mem ..).mp h

theorem UniformAt.named (u : UniformAt B P) (cap : Collects (ℵ_ 2) P)
    (hχ : (kSet P ∈ᴮ χ).atCond p) (hx : (x ∈ᴮ muSet P).atCond p) :
    (testAtCut χ x).atCond p ↔ (x ∈ᴮ namedSet P B).atCond p := by
  have tag (i : Mu) (r : P) (l : r ≤ p) :
      (testAtCut χ (slot P i)).atCond r ↔ (slot P i ∈ᴮ namedSet P B).atCond r := by
    rw [at_slot cap i (Value.down _ l hχ),← test_eq_of_bound cap le_rfl i,u _ le_rfl,slot_in]
    rfl
  constructor
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,d,i,e⟩ := named_index hx q l
    have rp := d.trans l
    exact ⟨r,d,mem_subst (eq_flip e) (eq_refl _ _)
      ((tag i r rp).mp (move_index e (Value.down _ rp h)))⟩
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,d,i,e⟩ := named_index hx q l
    have rp := d.trans l
    exact ⟨r,d,move_index (eq_flip e) ((tag i r rp).mpr
      (mem_subst e (eq_refl _ _) (Value.down _ rp h)))⟩



def truthSet (χ : Obj P) := comprehend (testAtCut χ) (muSet P)

theorem truthSet_at :
    (x ∈ᴮ truthSet χ).atCond p ↔ (x ∈ᴮ muSet P).atCond p ∧ (testAtCut χ x).atCond p := by
  have ext : B_ext (testAtCut χ) := fun _ _ _ h => move_index h.1 h.2
  rw [truthSet,← le_cone,mem_comprehend_iff₂ _ _ ext,le_cone]
  refine ⟨fun h => Value.regular (x ∈ᴮ muSet P ⊓ testAtCut χ x) ?_,
    fun ⟨a,b⟩ => pick_at x ⟨a,eq_refl _ _,b⟩⟩
  intro r l
  obtain ⟨s,d,z,m,e,t⟩ := (some_at ..).mp h r l
  exact ⟨s,d,mem_subst (eq_flip e) (eq_refl _ _) m,move_index (eq_flip e) t⟩

theorem named_member (h : (x ∈ᴮ namedSet P B).atCond p) : (x ∈ᴮ muSet P).atCond p := by
  rw [muSet,SmallName.slots,family_mem]
  intro q l
  obtain ⟨r,d,i,e⟩ := (family_mem ..).mp h q l
  exact ⟨r,d,i.val,e⟩

/-- Equality of sets in the extension. The cut can be an arbitrary
name above κ, so no decision of χ in the first universe is required. -/
theorem UniformAt.sets (u : UniformAt B P) (cap : Collects (ℵ_ 2) P)
    (hχ : (kSet P ∈ᴮ χ).atCond p) :
    (truthSet χ =ᴮ namedSet P B).atCond p := by
  rw [Internal.eq_iff]
  intro x q l
  rw [truthSet_at]
  exact ⟨fun a => (u.named cap (Value.down _ l hχ) a.1).mp a.2,
    fun a => ⟨named_member a,(u.named cap (Value.down _ l hχ) (named_member a)).mpr a⟩⟩

end Continuum.Iteration.Prescribe
end
