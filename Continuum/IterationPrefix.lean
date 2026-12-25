module

public import Continuum.TreeIteration

/-! # Actual prefix orders and Boolean side names -/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Set Value BooleanTest

variable {P I : Type} [Preorder P] [LinearOrder I] {T : Trees P I}
    {S R : Rules T} {A : Set I} {a b : Raw T}

/-- Only the rules on the support matter to legality. -/
theorem Valid.change (h : Valid S a) (eq : ∀ i ∈ a.supp, S i = R i) : Valid R a := by
  intro i hi
  have d := h i hi
  unfold Decides at *
  rwa [← eq i hi]

theorem Valid.restrict (h : Valid S a) (init : IsLowerSet A) :
    Valid S (a.restrict A) := by
  intro i hi
  have l : (a.restrict A).restrict (Iio i) ≤ a.restrict (Iio i) :=
    ⟨le_rfl,fun _ hj => ⟨⟨hj.1,init (le_of_lt hj.2) hi.2⟩,hj.2⟩,
      fun j _ => ⟨rfl,(T j _).refl _ _⟩⟩
  exact (h _ hi.1).mono l

omit [LinearOrder I] in
theorem Raw.splice (le : b ≤ a.restrict A) (dom : b.supp ⊆ A) : Compatible a b := by
  classical
  let z : Raw T := ⟨b.base,_,a.fin.union b.fin,
    fun i => if i ∈ A then b.side i else a.side i,
    fun i => if i ∈ A then b.node i else a.node i⟩
  have zb : z ≤ b := by
    refine ⟨le_rfl,subset_union_right,?_⟩
    intro i hi
    simp only [Extends,z,ite_eq_left (dom hi),true_and]
    exact (T i _).refl _ _
  refine ⟨z,⟨le.1,subset_union_left,?_⟩,zb⟩
  intro i hi
  by_cases m : i ∈ A
  · exact (zb.trans le).2.2 i ⟨hi,m⟩
  · simp only [Extends,z,ite_eq_right m,true_and]
    exact (T i _).refl _ _

abbrev Stage (S : Rules T) (A : Set I) := {a : Raw T // Valid S a ∧ a.supp ⊆ A}

open Classical in
def prior (S : Rules T) (A : Set I) : Rules T := fun j => if j ∈ A then S j else ∅

omit [LinearOrder I] in
theorem prior_eq (S : Rules T) (hi : i ∈ A) : prior S A i = S i := by simp [prior,hi]

namespace Plan
variable (D : Plan T)

abbrev Prefix (A : Set I) := Stage (prior D.terms A) A

def includeStage (A : Set I) (p : D.Prefix A) : D.Cond :=
  ⟨p.val,p.property.1.change (fun _ hi => prior_eq _ (p.property.2 hi))⟩

def restrictTo (init : IsLowerSet A) : Projection D.Cond (D.Prefix A) where
  proj p := ⟨p.val.restrict A,(p.property.restrict init).change
    (fun _ hi => (prior_eq _ hi.2).symm),inter_subset_right⟩
  mono _ _ h := Raw.restrict_mono h _
  lift p q h := by
    have co : Compatible p.val q.val := Raw.splice h q.property.2
    obtain ⟨r,u,v,g,_⟩ := p.property.joint (D.includeStage A q).property co
    exact ⟨⟨r,g⟩,u,Raw.restrict_le v q.property.2⟩

theorem prefix_cone (init : IsLowerSet A) (r : D.Prefix A) :
    pull (D.restrictTo init) (cone r) = cone (D.includeStage A r) := by
  apply le_antisymm
  · intro p h q qp
    let π := D.restrictTo init
    obtain ⟨s,sq,sr⟩ := h (π.proj q) (π.mono qp)
    obtain ⟨t,tq,ts⟩ := π.lift q s sq
    have cut : t.val.restrict A ≤ r.val := (show π.proj t ≤ r from ts.trans sr)
    exact ⟨t,tq,(t.val.below_restrict A).trans cut⟩
  · apply le_cone.mpr
    have l : (D.restrictTo init).proj (D.includeStage A r) ≤ r :=
      Raw.restrict_le le_rfl r.property.2
    exact fun _ h => ⟨_,le_rfl,h.trans l⟩

/-- The positive value of the selected side, evaluated in the full order. -/
def sideValue (i : I) : Value D.Cond :=
  ⨆ t : D.terms i, cone (⟨t.val,D.legal _ _ t.property⟩ : D.Cond)

theorem supports {p : D.Cond} {i : I} (m : i ∈ p.val.supp) :
    (D.sideValue i).atCond p ↔ p.val.side i = true := by
  constructor
  · intro h
    by_contra no
    have d := p.property _ m
    rw [Bool.eq_false_iff.mpr no] at d
    obtain ⟨q,l,t,hit⟩ := (some_at ..).mp h p le_rfl
    obtain ⟨r,rq,rt⟩ := hit q le_rfl
    have rp : r.val ≤ p.val := rq.trans l
    exact d _ t.property ⟨r.val,rp.trans (p.val.below_restrict _),rt⟩
  · intro e
    have d := p.property _ m
    rw [e] at d
    obtain ⟨t,ht,le⟩ := d
    have l : p ≤ (⟨t,D.legal _ _ ht⟩ : D.Cond) := (p.val.below_restrict _).trans le
    apply (some_at ..).mpr
    exact fun q qp => ⟨q,le_rfl,⟨t,ht⟩,fun r rq => ⟨r,le_rfl,rq.trans (qp.trans l)⟩⟩

theorem side_eq {i : I} (init : IsLowerSet A) (x : Value (D.Prefix A))
    (terms : D.terms i = Subtype.val '' {p : D.Prefix A | x.atCond p}) :
    D.sideValue i = pull (D.restrictTo init) x := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    obtain ⟨p,hp,eq⟩ := (show t.val ∈ Subtype.val '' {p : D.Prefix A | x.atCond p}
      from terms ▸ t.property)
    apply le_cone.mpr
    have le : (D.restrictTo init).proj ⟨t.val,D.legal _ _ t.property⟩ ≤ p :=
      Raw.restrict_le eq.ge p.property.2
    exact x.down le hp
  · intro p h
    let q := (D.restrictTo init).proj p
    have m : q.val ∈ D.terms i := terms.symm ▸ mem_image_of_mem _ (show x.atCond q from h)
    apply (some_at ..).mpr
    exact fun r rp => ⟨r,le_rfl,⟨q.val,m⟩,fun s sr =>
      ⟨s,le_rfl,(show s.val ≤ p.val from sr.trans rp).trans (p.val.below_restrict A)⟩⟩

end Plan
variable [WellFoundedLT I]

/-- A name may depend on the entire preceding forcing, with the option
to use the same earlier cut at several successive coordinates. -/
theorem choose_names (T : Trees P I) (cut : I → Set I)
    (early : ∀ i, cut i ⊆ Iio i) (init : ∀ i, IsLowerSet (cut i))
    (next : ∀ i, ∀ S : Rules T, Value (Stage S (cut i))) :
    ∃ D : Plan T, ∀ i, D.sideValue i =
      pull (D.restrictTo (init i)) (next i (prior D.terms (cut i))) := by
  classical
  let positives (i : I) (S : Rules T) :=
    Subtype.val '' {p : Stage S (cut i) | (next i S).atCond p}
  let step (i : I) (rec : ∀ j, j < i → Set (Raw T)) :=
    positives i (fun j => if h : j ∈ cut i then rec j (early i h) else ∅)
  let S : Rules T := (wellFounded_lt (α := I)).fix step
  have eq (i : I) : S i = positives i (prior S (cut i)) := by
    change wellFounded_lt.fix step i = _
    rw [WellFounded.fix_eq]
    unfold step
    apply congrArg (positives i)
    funext j
    by_cases h : j ∈ cut i <;> simp [prior,h,S]
    rfl
  have ok (i) (a) (ha : a ∈ S i) : Valid S a ∧ a.supp ⊆ Iio i := by
    rw [eq] at ha
    obtain ⟨p,_,rfl⟩ := ha
    exact ⟨p.property.1.change (fun _ h => prior_eq _ (p.property.2 h)),
      p.property.2.trans (early i)⟩
  let D : Plan T := ⟨S,fun i a ha => (ok i a ha).2,fun i a ha => (ok i a ha).1⟩
  exact ⟨D,fun i => D.side_eq (init i) _ (eq i)⟩

end Continuum.Iteration
end
