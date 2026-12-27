import SingularStepCheck
namespace Singular.Godel
open Continuum.Language Matrix
variable {α : Type} {A U F i b M : Z}

def buildM (d a f b m : α) : Matrix α :=
  let g := fun i : α => some (some i)
  let up := fun i : α => some (g i)
  let lo := Matrix.all b (Matrix.all (some d)
    ((Matrix.link (g f) (some none) none).imp (lowerM (g d) (g a) none (g m))))
  let hi := Matrix.all m (Matrix.ex (some b) (Matrix.ex (g d)
    ((Matrix.link (up f) (some none) none).and (upperM (up d) (up a) none (some (some none))))))
  lo.and hi

def Build (U A F b M : Z) :=
  (∀ j ∈ b, ∀ y ∈ U, pr j y ∈ F → step A y ⊆ M) ∧
  (∀ z ∈ M, ∃ j ∈ b, ∃ y ∈ U, pr j y ∈ F ∧ z ∈ step A y)

theorem buildEval (d a f b m : α) (s : α → Z) (H : House (s d))
    (hm : s m ∈ s d) :
    (buildM d a f b m).eval belongs s ↔ Build (s d) (s a) (s f) (s b) (s m) := by
  simp only [Build,buildM,eval_and,eval_imp,eval_all,eval_ex,eval_link,link_iff,add_some,add_none,belongs]
  apply and_congr
  · refine forall_congr' fun j => imp_congr_right fun _ =>
      forall_congr' fun y => imp_congr_right fun hy => imp_congr_right fun _ => ?_
    exact lowerEval _ _ _ _ _ H hy hm
  · refine forall_congr' fun z => imp_congr_right fun hz => exists_congr fun j =>
      and_congr_right fun _ => exists_congr fun y => and_congr_right fun hy => and_congr Iff.rfl ?_
    exact upperEval _ _ _ _ _ H hy (H.down hm hz)

def traceM (d a f b m : α) : Matrix α :=
  let g := fun i : α => some (some i)
  let total := Matrix.all b (Matrix.ex (some d) (Matrix.link (g f) (some none) none))
  let history := Matrix.all b (Matrix.all (some d)
    ((Matrix.link (g f) (some none) none).imp (buildM (g d) (g a) (g f) (some none) none)))
  (houseM d).and ((Matrix.mem m d).and
    (total.and (history.and (buildM d a f b m))))

structure Trace (U A F b M : Z) : Prop where
  house : House U
  inside : M ∈ U
  total : ∀ j ∈ b, ∃ y ∈ U, pr j y ∈ F
  previous : ∀ j ∈ b, ∀ y ∈ U, pr j y ∈ F → Build U A F j y
  last : Build U A F b M

theorem traceEval (d a f b m : α) (s : α → Z) :
    (traceM d a f b m).eval belongs s ↔ Trace (s d) (s a) (s f) (s b) (s m) := by
  simp only [traceM,evalHouse,eval_and,eval_imp,eval_all,eval_ex,eval_link,eval_mem,link_iff,
    add_some,add_none,belongs]
  constructor
  · rintro ⟨H,u,l,h,k⟩
    refine ⟨H,u,l,fun j hj y hy w => ?_,(buildEval _ _ _ _ _ _ H u).mp k⟩
    exact (buildEval (some (some d)) (some (some a)) (some (some f))
      (some none) none (add (add s j) y) H hy).mp (h j hj y hy w)
  · rintro ⟨H,u,l,h,k⟩
    refine ⟨H,u,l,fun j hj y hy w => ?_,(buildEval _ _ _ _ _ _ H u).mpr k⟩
    exact (buildEval (some (some d)) (some (some a)) (some (some f))
      (some none) none (add (add s j) y) H hy).mpr (h j hj y hy w)

theorem stageUnique (h : Trace U A F b M) (ord : b.IsOrdinal) : M = stage A b := by
  induction b using ZFSet.inductionOn generalizing M with
  | _ b ih =>
    have prior (j : Z) (l : j ∈ b) (y : Z) (m : y ∈ U) (p : pr j y ∈ F) :
        y = stage A j :=
      ih j l ⟨h.house,m,fun i hi => h.total i (ord.mem_trans hi l),
        fun i hi => h.previous i (ord.mem_trans hi l),h.previous j l y m p⟩ (ord.mem l)
    apply ZFSet.ext
    intro z
    rw [stage_mem]
    constructor
    · intro u
      obtain ⟨j,l,y,m,p,v⟩ := h.last.2 z u
      exact ⟨j,l,prior j l y m p ▸ v⟩
    · rintro ⟨j,l,v⟩
      obtain ⟨y,m,p⟩ := h.total j l
      exact h.last.1 j l y m p ((prior j l y m p).symm ▸ v)

end Singular.Godel
