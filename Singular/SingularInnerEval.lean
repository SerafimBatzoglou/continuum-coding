import SingularAgreement
/-! Closure under evaluation follows from bounded separation and ordinary
well-founded recursion, with an explicit bounded edge test. -/
noncomputable section
namespace Singular.Inner
open Continuum Language Godel Recipe
open Language.Matrix (add_none add_some)
variable {M : Z → Prop} {A U r : Z}

def Separate (M : Z → Prop) :=
  ∀ U A : Z, M U → M A → ∀ p : Language.Matrix Slot,
    ∃ R : Z, M R ∧ R ⊆ op .prod U U ∧ ∀ x ∈ U, ∀ y ∈ U,
      pr x y ∈ R ↔ p.eval belongs (slots U A x y)

structure InnerZF (M : Z → Prop) : Prop where
  base : ∀ x, ClassOf ∅ x → M x
  trans : ∀ x, M x → ∃ U, M U ∧ U.IsTransitive ∧ x ∈ U
  sep : Separate M
  recurs : Collapse M
  power : ∀ x, M x → ∃ B, M B ∧ ∀ y, M y → (y ∈ B ↔ y ⊆ x)

def ModelTheorem := ∀ A : Z, Criteria (ClassOf A) → InnerZF (ClassOf A)

def edgeTest : Language.Matrix Slot :=
  Language.Matrix.ex Slot.k ((Language.Matrix.link (some Slot.w) (some Slot.x) none).and
    (activeM (some Slot.k) (some Slot.b) none))

theorem edgeTest_exact (u : U.IsTransitive) (n : r ∈ U) (s : Z) :
    edgeTest.eval belongs (slots U A s r) ↔ ∃ c, pr s c ∈ r ∧ Active A c := by
  rw [edgeTest,Language.Matrix.eval_ex]
  constructor
  · rintro ⟨c,t,h⟩
    rw [Language.Matrix.eval_and,Language.Matrix.eval_link,add_none,add_some,add_some,link_iff] at h
    exact ⟨c,h.1,(activeEval _ _ _ _ u t).mp h.2⟩
  · rintro ⟨c,m,t⟩
    have g := (fields u (u _ n m)).2
    refine ⟨c,g,?_⟩
    rw [Language.Matrix.eval_and,Language.Matrix.eval_link,add_none,add_some,add_some,link_iff]
    exact ⟨m,(activeEval _ _ _ _ u g).mpr t⟩

theorem innerValue (z : InnerZF M) (a : M A) (m : M r) : M (value A r) := by
  obtain ⟨U,k,u,n⟩ := z.trans r m
  obtain ⟨R,l,sub,b⟩ := z.sep U A k a edgeTest
  have e (x y : ↥U) : rel U R x y ↔ ∃ c, pr x.val c ∈ y.val ∧ Active A c :=
    (b _ x.property _ y.property).trans (edgeTest_exact u y.property x.val)
  have wf : WellFounded (rel U R) := by
    apply Subrelation.wf _ (InvImage.wf Subtype.val rankWF)
    intro x y d
    obtain ⟨c,j,_⟩ := (e x y).mp d
    exact childRank j
  obtain ⟨f,h,g⟩ := z.recurs U R k l sub wf
  have eq (i : ↥U) : f i = value A i.val := by
    induction i using wf.induction with
    | h i ih =>
      apply ZFSet.ext
      intro y
      rw [g,value_mem]
      constructor
      · rintro ⟨j,d,rfl⟩
        obtain ⟨c,t,w⟩ := (e j i).mp d
        exact ⟨_,c,t,w,(ih j d).symm⟩
      · rintro ⟨s,c,t,w,rfl⟩
        let j : ↥U := ⟨s,(fields u (u _ i.property t)).1⟩
        have d := (e j i).mpr ⟨c,t,w⟩
        exact ⟨_,d,ih j d⟩
  rw [← show f ⟨r,n⟩ = value A r from eq _]
  exact h _

theorem covered (z : ModelTheorem) {a x : V} (h : Source a x) : ClassOf a.val x.val := by
  obtain ⟨r,g,t⟩ := h
  have q := z a.val (criteria _)
  rw [← t]
  exact innerValue q (hasPredicate _) (q.base _ g)

end Singular.Inner
end
