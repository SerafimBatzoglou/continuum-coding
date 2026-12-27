import SingularTrace
noncomputable section
namespace Singular.Godel
open Continuum.Language Matrix
variable {α : Type} {U F A b x M : Z}

def graph (A b : Z) : Z := ZFSet.range (fun i : ↥b => pr i.val (stage A i.val))
theorem graph_iff (j y : Z) : pr j y ∈ graph A b ↔ j ∈ b ∧ y = stage A j := by
  rw [graph,ZFSet.mem_range]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨rfl,e⟩ := ZFSet.pair_inj.mp h
    exact ⟨i.property,e.symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨⟨_,h⟩,rfl⟩

theorem fromGraph (H : House U) (k : graph A b ∈ U) {j : Z} (l : j ⊆ b) :
    Build U A (graph A b) j (stage A j) := by
  constructor
  · intro i d y _ p
    rw [((graph_iff _ _).mp p).2]
    exact fun _ m => extendStage d m
  · intro z h
    obtain ⟨i,d,e⟩ := stage_mem.mp h
    have p : pr i (stage A i) ∈ graph A b := (graph_iff _ _).mpr ⟨l d,rfl⟩
    exact ⟨i,d,_,(H.fields (H.down k p)).2,p,e⟩

theorem traceExists (A : Z) (ord : b.IsOrdinal) :
    ∃ U F, Trace U A F b (stage A b) := by
  obtain ⟨U,H,h⟩ := largeHouse (pr (graph A b) (stage A b))
  obtain ⟨k,m⟩ := H.fields h
  refine ⟨U,graph A b,H,m,?_,?_,fromGraph H k (fun _ d => d)⟩
  · intro j l
    have p : pr j (stage A j) ∈ graph A b := (graph_iff _ _).mpr ⟨l,rfl⟩
    exact ⟨_,(H.fields (H.down k p)).2,p⟩
  · intro j l y _ d
    rw [((graph_iff _ _).mp d).2]
    exact fromGraph H k (ord.subset_of_mem l)

theorem ordinal (b : Z) : Checks.Ord belongs b ↔ b.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  exact Iff.rfl

def checkM (a b m w : α) :=
  let g := fun i : α => some (some i)
  (Matrix.ordinal b).and (Matrix.ex w (Matrix.ex (some w)
    (traceM (some none) (g a) none (g b) (g m))))

theorem checkEval (a b m w : α) (s : α → Z) :
    (checkM a b m w).eval belongs s ↔ (s b).IsOrdinal ∧
    ∃ U ∈ s w, ∃ F ∈ s w, Trace U (s a) F (s b) (s m) := by
  simp only [checkM,eval_and,eval_ordinal,ordinal,eval_ex,traceEval,add_some,add_none,belongs]

theorem certificate (A b M : Z) :
    (∃ w : Z, b.IsOrdinal ∧ ∃ U ∈ w, ∃ F ∈ w, Trace U A F b M) ↔
    b.IsOrdinal ∧ M = stage A b := by
  constructor
  · rintro ⟨_,o,_,_,_,_,h⟩
    exact ⟨o,stageUnique h o⟩
  · rintro ⟨o,rfl⟩
    obtain ⟨U,F,h⟩ := traceExists A o
    exact ⟨{U,F},o,U,by simp,F,by simp,h⟩

end Singular.Godel
end
