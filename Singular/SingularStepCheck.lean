import SingularStages
namespace Singular.Godel
open Continuum.Language Matrix
variable {α : Type}

def ten : List Op := [.pair,.prod,.rel,.diff,.cap,.union,.dom,.inv,.swap,.rot]
theorem listed (i : Op) : i ∈ ten := by cases i <;> decide
def each (l : List Op) (d : α) (P : Op → Matrix α) :=
  l.foldr (fun i r => (P i).and r) (Matrix.eq d d)
def anyOp (d : α) (P : Op → Matrix α) := (each ten d (fun i => (P i).neg)).neg

theorem eachEval (l : List Op) (d : α) (P : Op → Matrix α) (s : α → Z) :
    (each l d P).eval belongs s ↔ ∀ i ∈ l, (P i).eval belongs s := by
  induction l with
  | nil => simp [each]
  | cons a l ih =>
    change ((P a).and (each l d P)).eval belongs s ↔ _
    rw [eval_and,ih,List.forall_mem_cons]
theorem tenEval (d : α) (P : Op → Matrix α) (s : α → Z) :
    (each ten d P).eval belongs s ↔ ∀ i, (P i).eval belongs s := by
  rw [eachEval]
  exact ⟨fun h i => h i (listed i),fun h i _ => h i⟩
theorem anyEval (d : α) (P : Op → Matrix α) (s : α → Z) :
    (anyOp d P).eval belongs s ↔ ∃ i, (P i).eval belongs s := by
  simp only [anyOp,eval_neg,tenEval,not_forall,not_not]

/-- Forward generation from one earlier stage m into a proposed stage n. -/
def lowerM (d a m n : α) : Matrix α :=
  let f := fun i : α => some (some i)
  let inputs := Matrix.all m (Matrix.all (some m) (each ten (f d) fun i =>
    Matrix.ex (f n) (opM i (some (f d)) (some (some none)) (some none) none)))
  (Matrix.mem a n).and ((Matrix.mem m n).and ((Matrix.subset m n).and
    ((Matrix.all m (Matrix.subset none (some n))).and inputs)))

theorem lowerEval (d a m n : α) (s : α → Z) (H : House (s d))
    (hm : s m ∈ s d) (hn : s n ∈ s d) :
    (lowerM d a m n).eval belongs s ↔ step (s a) (s m) ⊆ s n := by
  simp only [lowerM,eval_and,eval_mem,eval_subset,eval_all,tenEval,eval_ex,
    add_some,add_none,Checks.Subset,belongs]
  have e (x y : Z) (hx : x ∈ s m) (hy : y ∈ s m) (i : Op) (z : Z) (hz : z ∈ s n) :=
    evalOp i (some (some (some d))) (some (some none)) (some none) none
      (add (add (add s x) y) z) H (H.down hm hx) (H.down hm hy) (H.down hn hz)
  constructor
  · rintro ⟨p,q,u,v,r⟩ z hz
    rcases step_mem.mp hz with eq|eq|l|⟨x,hx,l⟩|⟨x,hx,y,hy,i,eq⟩
    · exact eq.symm ▸ p
    · exact eq.symm ▸ q
    · exact u _ l
    · exact v _ hx _ l
    · obtain ⟨w,hw,t⟩ := r x hx y hy i
      have f : w = op i x y := (e x y hx hy i w hw).mp t
      exact (f.trans eq.symm) ▸ hw
  · intro h
    refine ⟨h (step_mem.mpr (.inl rfl)),h (step_mem.mpr (.inr (.inl rfl))),
      fun _ l => h (step_mem.mpr (.inr (.inr (.inl l)))),
      fun x l _ k => h (step_mem.mpr (.inr (.inr (.inr (.inl ⟨x,l,k⟩))))),?_⟩
    intro x hx y hy i
    have r : op i x y ∈ s n := h (step_mem.mpr (.inr (.inr (.inr (.inr
      ⟨x,hx,y,hy,i,rfl⟩)))))
    exact ⟨_,r,(e x y hx hy i _ r).mpr rfl⟩

/-- The reverse test checks the provenance of a given element. -/
def upperM (d a m z : α) : Matrix α :=
  let f := fun i : α => some (some i)
  let made := Matrix.ex m (Matrix.ex (some m) (anyOp (f d) fun i =>
    opM i (f d) (some none) none (f z)))
  (Matrix.eq z a).or ((Matrix.eq z m).or ((Matrix.mem z m).or
    ((Matrix.ex m (Matrix.mem (some z) none)).or made)))

theorem upperEval (d a m z : α) (s : α → Z) (H : House (s d))
    (hm : s m ∈ s d) (hz : s z ∈ s d) :
    (upperM d a m z).eval belongs s ↔ s z ∈ step (s a) (s m) := by
  simp only [upperM,eval_or,eval_eq,eval_mem,eval_ex,anyEval,add_some,add_none,belongs,step_mem]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_)))
  refine exists_congr fun x => and_congr_right fun hx =>
    exists_congr fun y => and_congr_right fun hy => exists_congr fun i => ?_
  exact evalOp i (some (some d)) (some none) none (some (some z)) (add (add s x) y)
    H (H.down hm hx) (H.down hm hy) hz

end Singular.Godel
