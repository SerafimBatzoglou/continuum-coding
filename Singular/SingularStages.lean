import SingularOpSyntax
/-! A cumulative hierarchy and the hypotheses of Jech 13.9. -/
noncomputable section
namespace Singular.Godel
open Ordinal
open scoped ZFSet
variable {A M x y z b c : Z}

def batch (M : Z) : Z :=
  ZFSet.range (fun t : Op × (↥M × ↥M) => op t.1 t.2.1.val t.2.2.val)

def step (A M : Z) : Z := ({A,M} : Z) ∪ (M ∪ ((⋃₀ M) ∪ batch M))

theorem step_mem : z ∈ step A M ↔ z = A ∨ z = M ∨ z ∈ M ∨ (∃ u ∈ M, z ∈ u) ∨
    ∃ u ∈ M, ∃ v ∈ M, ∃ i, z = op i u v := by
  simp only [step,ZFSet.mem_union,ZFSet.mem_pair,or_assoc,ZFSet.mem_sUnion,batch,ZFSet.mem_range]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_)))
  constructor
  · rintro ⟨⟨i,u,v⟩,e⟩
    exact ⟨_,u.property,_,v.property,i,e.symm⟩
  · rintro ⟨u,k,v,l,i,rfl⟩
    exact ⟨⟨i,⟨u,k⟩,⟨v,l⟩⟩,rfl⟩

def stage (A : Z) : Z → Z :=
  ZFSet.mem_wf.fix (C := fun _ : Z => Z) fun b f =>
    ⋃ i : ↥b, step A (f i.val i.property)

theorem stage_eq (A b : Z) : stage A b = ⋃ i : ↥b, step A (stage A i.val) :=
  WellFounded.fix_eq _ _ _

theorem stage_mem : z ∈ stage A b ↔ ∃ i ∈ b, z ∈ step A (stage A i) := by
  rw [stage_eq,ZFSet.mem_iUnion]
  exact ⟨fun ⟨i,m⟩ => ⟨_,i.property,m⟩,fun ⟨i,l,m⟩ => ⟨⟨i,l⟩,m⟩⟩

theorem extendStage (h : b ∈ c) (m : x ∈ step A (stage A b)) : x ∈ stage A c :=
  stage_mem.mpr ⟨_,h,m⟩
theorem increase (h : b ∈ c) : stage A b ⊆ stage A c :=
  fun _ m => extendStage h (step_mem.mpr (.inr (.inr (.inl m))))

def ClassOf (A x : Z) : Prop := ∃ b : Z, b.IsOrdinal ∧ x ∈ stage A b

def Universal (P : Z → Prop) := ∀ S : Z, (∀ z ∈ S, P z) → ∃ B, P B ∧ S ⊆ B
structure Criteria (P : Z → Prop) : Prop where
  transitive : ∀ ⦃x y⦄, P x → y ∈ x → P y
  operations : ∀ i, ∀ ⦃x y⦄, P x → P y → P (op i x y)
  universal : Universal P

theorem more (h : b.IsOrdinal) (m : x ∈ step A (stage A b)) : ClassOf A x :=
  ⟨_,ZFSet.isOrdinal_succ h,extendStage (ZFSet.mem_insert_iff.mpr (.inl rfl)) m⟩

theorem hasPredicate (A : Z) : ClassOf A A :=
  more ZFSet.isOrdinal_empty (step_mem.mpr (.inl rfl))

theorem hasLevel (A : Z) (h : b.IsOrdinal) : ClassOf A (stage A b) :=
  more h (step_mem.mpr (.inr (.inl rfl)))

theorem boundedStages (A S : Z) (h : ∀ z ∈ S, ClassOf A z) :
    ∃ b : Z, b.IsOrdinal ∧ S ⊆ stage A b := by
  choose f ho hf using fun i : ↥S => h i.val i.property
  let d := (ZFSet.range f).rank
  refine ⟨d.toZFSet,ZFSet.isOrdinal_toZFSet _,?_⟩
  intro z hz
  let i : ↥S := ⟨z,hz⟩
  have l : f i ∈ d.toZFSet := by
    rw [← (ho i).toZFSet_rank_eq]
    exact toZFSet_mem_toZFSet_iff.mpr (ZFSet.rank_lt_of_mem (ZFSet.mem_range_self i))
  exact increase l (hf i)

theorem criteria (A : Z) : Criteria (ClassOf A) := by
  constructor
  · rintro x y ⟨b,h,m⟩ l
    exact more h (step_mem.mpr (.inr (.inr (.inr (.inl ⟨x,m,l⟩)))))
  · intro i x y hx hy
    obtain ⟨b,h,l⟩ := boundedStages A {x,y} (by
      intro z m
      rcases ZFSet.mem_pair.mp m with rfl|rfl <;> assumption)
    exact more h (step_mem.mpr (.inr (.inr (.inr (.inr
      ⟨x,l (by simp),y,l (by simp),i,rfl⟩)))))
  · intro S h
    obtain ⟨b,o,l⟩ := boundedStages A S h
    exact ⟨_,hasLevel A o,l⟩
end Singular.Godel
end
