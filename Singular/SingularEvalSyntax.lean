import SingularEval
noncomputable section
namespace Singular.Recipe
open Continuum Language Matrix Godel
variable {α : Type}

def childM (d f s x : α) := Matrix.ex x
  ((Matrix.mem none (some d)).and (Matrix.link (some f) (some s) none))

def forwardM (u a d f r x : α) :=
  let k := fun i : α => some (some i)
  Matrix.all u (Matrix.all (some u) ((Matrix.link (k r) (some none) none).imp
    ((activeM (k u) (k a) none).imp (childM (k d) (k f) (some none) (k x)))))

def sourceM (u a f r y : α) :=
  let k := fun i : α => some (some i)
  Matrix.ex u (Matrix.ex (some u) ((Matrix.link (k r) (some none) none).and
    ((activeM (k u) (k a) none).and (Matrix.link (k f) (some none) (k y)))))

def backM (u a d f r x : α) := Matrix.all x
  ((Matrix.mem none (some d)).and (sourceM (some u) (some a) (some f) (some r) none))

def matchM (u a d f r x : α) := (forwardM u a d f r x).and (backM u a d f r x)

def everyM (u a d f : α) :=
  let k := fun i : α => some (some i)
  Matrix.all u (Matrix.all (some d) ((Matrix.link (k f) (some none) none).imp
    (matchM (k u) (k a) (k d) (k f) (some none) none)))

def evalM (a r x u d f : α) :=
  (Matrix.trans u).and ((Matrix.mem r u).and ((Matrix.mem x d).and
    ((Matrix.link f r x).and (everyM u a d f))))

theorem matchEval (u a d f r x : α) (v : α → Z) (tr : (v u).IsTransitive) :
    (matchM u a d f r x).eval belongs v ↔ Match (v u) (v a) (v d) (v f) (v r) (v x) := by
  simp only [matchM,forwardM,backM,childM,sourceM,eval_all,eval_ex,eval_and,eval_imp,
    eval_mem,eval_link,add_none,add_some,link_iff,belongs,Match]
  have eq (s c : Z) (m : c ∈ v u) := activeEval (some (some u)) (some (some a)) none
    (add (add v s) c) tr m
  have eq' (y s c : Z) (m : c ∈ v u) := activeEval (some (some (some u)))
    (some (some (some a))) none (add (add (add v y) s) c) tr m
  constructor
  · rintro ⟨l,b⟩
    refine ⟨fun s i c j k h => l _ i _ j k ((eq _ _ j).mpr h),?_⟩
    intro y m
    obtain ⟨h,s,i,c,j,k,g,t⟩ := b _ m
    exact ⟨h,s,i,c,j,k,(eq' _ _ _ j).mp g,t⟩
  · rintro ⟨l,b⟩
    refine ⟨fun s i c j k h => l _ i _ j k ((eq _ _ j).mp h),?_⟩
    intro y m
    obtain ⟨h,s,i,c,j,k,g,t⟩ := b _ m
    exact ⟨h,s,i,c,j,k,(eq' _ _ _ j).mpr g,t⟩

theorem meaning (a r x u d f : α) (v : α → Z) :
    (evalM a r x u d f).eval belongs v ↔ Eval (v a) (v r) (v x) (v u) (v d) (v f) := by
  simp only [evalM,everyM,eval_trans,eval_all,eval_imp,eval_and,eval_mem,eval_link,add_some,
    add_none,link_iff,belongs,Checks.Trans,Checks.Subset]
  have eq (s y : Z) (tr : (v u).IsTransitive) :=
    matchEval (some (some u)) (some (some a)) (some (some d)) (some (some f))
      (some none) none (add (add v s) y) tr
  constructor
  · rintro ⟨t,b,e,l,h⟩
    have tr : (v u).IsTransitive := fun _ i _ j => t _ i _ j
    exact ⟨tr,b,e,l,fun s i y j k => (eq s y tr).mp (h s i y j k)⟩
  · intro e
    exact ⟨fun s i _ j => e.trans s i j,e.root,e.output,e.hit,
      fun s i y j k => (eq s y e.trans).mpr (e.all s i y j k)⟩

end Singular.Recipe
end
