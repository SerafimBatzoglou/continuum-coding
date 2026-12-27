import SingularOps
/-! Bounded graphs for all ten operations. Quantifiers range over inputs
    and one supplied transitive, ordered-pair-closed set. -/
namespace Singular.Godel
open Continuum.Language Matrix
variable {α : Type} {U x y z u v w : Z}

theorem duo_iff (x y z : Z) : Checks.Duo belongs z x y ↔ z = ({x,y} : Z) := by
  constructor
  · rintro ⟨a,b,c⟩
    apply ZFSet.ext
    intro p
    rw [ZFSet.mem_pair]
    exact ⟨c p,fun h => h.elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b)⟩
  · rintro rfl
    exact ⟨by simp [belongs],by simp [belongs],fun _ => ZFSet.mem_pair.mp⟩

theorem pair_iff (x y z : Z) : Checks.Pair belongs z x y ↔ z = pr x y := by
  simp only [Checks.Pair,duo_iff,exists_eq_right,belongs]
  have e : ({x,x} : Z) = {x} := by simp
  rw [e]
  constructor
  · rintro ⟨a,b,c⟩
    apply ZFSet.ext
    intro p
    rw [pr,ZFSet.pair,ZFSet.mem_pair]
    exact ⟨c p,fun h => h.elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b)⟩
  · rintro rfl
    exact ⟨by simp [pr,ZFSet.pair],by simp [pr,ZFSet.pair],fun _ => ZFSet.mem_pair.mp⟩

theorem link_iff (x y z : Z) : Checks.Link belongs z x y ↔ pr x y ∈ z := by
  simp only [Checks.Link,pair_iff,exists_eq_right,belongs]

def houseM (d : α) := (Matrix.trans d).and
  (Matrix.all d (Matrix.all (some d) (Matrix.ex (some (some d))
    (Matrix.pair none (some (some none)) (some none)))))

theorem evalHouse (d : α) (a : α → Z) :
    (houseM d).eval belongs a ↔ House (a d) := by
  simp only [houseM,eval_and,eval_trans,eval_all,eval_ex,eval_pair,add_none,add_some,pair_iff,
    belongs,exists_eq_right,Checks.Trans,Checks.Subset]
  exact ⟨fun h => ⟨fun _ _ p q => h.1 _ p _ q,fun _ _ p q => h.2 _ p _ q⟩,
    fun h => ⟨fun _ p _ q => h.down p q,fun _ p _ q => h.pair p q⟩⟩

def tripleM (d t a b c : α) := Matrix.ex d
  ((Matrix.pair none (some a) (some b)).and (Matrix.pair (some t) none (some c)))
def tripleIn (d t a b c : α) := Matrix.ex d
  ((Matrix.pair none (some a) (some b)).and (Matrix.link (some t) none (some c)))

def ternary (i : Bool) (d t z : α) :=
  let f := fun j : α => some (some (some j))
  let a := some (some none)
  let b := some none
  let first := if i then tripleIn (f d) (f t) b none a else tripleIn (f d) (f t) a none b
  Matrix.ex d (Matrix.ex (some d) (Matrix.ex (some (some d))
    (first.and (tripleM (f d) (f z) a b none))))

def rawM (i : Op) (d x y z : α) : Matrix α :=
  let f := fun j : α => some (some j)
  let a := some none
  match i with
  | .pair => (Matrix.eq z x).or (Matrix.eq z y)
  | .prod => Matrix.ex x (Matrix.ex (some y) (Matrix.pair (f z) a none))
  | .rel => Matrix.ex x (Matrix.ex (some y)
      ((Matrix.pair (f z) a none).and (Matrix.mem a none)))
  | .diff => (Matrix.mem z x).and (Matrix.mem z y).neg
  | .cap => (Matrix.mem z x).and (Matrix.mem z y)
  | .union => Matrix.ex x (Matrix.mem (some z) none)
  | .dom => Matrix.ex d (Matrix.link (some x) (some z) none)
  | .inv => Matrix.ex d (Matrix.ex (some d)
      ((Matrix.link (f x) none a).and (Matrix.pair (f z) a none)))
  | .swap => ternary false d x z
  | .rot => ternary true d x z

theorem evalRaw (i : Op) (d x y z : α) (s : α → Z)
    (H : House (s d)) (hx : s x ∈ s d) :
    (rawM i d x y z).eval belongs s ↔ raw i (s x) (s y) (s z) := by
  cases i <;> simp only [rawM,raw,ternary,tripleIn,tripleM,Bool.false_eq_true,
    ite_false,ite_true,eval_and,eval_or,eval_neg,eval_ex,eval_pair,eval_link,eval_mem,
    eval_eq,add_some,add_none,pair_iff,link_iff,belongs]
  · constructor
    · rintro ⟨v,_,a⟩; exact ⟨v,a⟩
    · rintro ⟨v,a⟩; exact ⟨v,(H.fields (H.down hx a)).2,a⟩
  · constructor
    · rintro ⟨u,_,v,_,a,b⟩; exact ⟨u,v,a,b⟩
    · rintro ⟨u,v,a,b⟩
      obtain ⟨e,f⟩ := H.fields (H.down hx a)
      exact ⟨u,f,v,e,a,b⟩
  · constructor
    · rintro ⟨u,_,v,_,w,_,⟨_,_,rfl,a⟩,_,_,rfl,b⟩; exact ⟨u,v,w,a,b⟩
    · rintro ⟨u,v,w,a,b⟩
      obtain ⟨e,f,g⟩ := H.fields3 (H.down hx a)
      exact ⟨u,e,v,g,w,f,⟨_,H.pair e f,rfl,a⟩,_,H.pair e g,rfl,b⟩
  · constructor
    · rintro ⟨u,_,v,_,w,_,⟨_,_,rfl,a⟩,_,_,rfl,b⟩; exact ⟨u,v,w,a,b⟩
    · rintro ⟨u,v,w,a,b⟩
      obtain ⟨e,f,g⟩ := H.fields3 (H.down hx a)
      exact ⟨u,g,v,e,w,f,⟨_,H.pair e f,rfl,a⟩,_,H.pair g e,rfl,b⟩

def equivM (P Q : Matrix α) := (P.imp Q).and (Q.imp P)
theorem evalEquiv (P Q : Matrix α) (s : α → Z) :
    (equivM P Q).eval belongs s ↔ (P.eval belongs s ↔ Q.eval belongs s) := by
  simp only [equivM,eval_and,eval_imp,iff_iff_implies_and_implies]

def opM (i : Op) (d x y z : α) : Matrix α :=
  Matrix.all d (equivM (Matrix.mem none (some z)) (rawM i (some d) (some x) (some y) none))

theorem evalOp (i : Op) (d x y z : α) (s : α → Z)
    (H : House (s d)) (hx : s x ∈ s d) (hy : s y ∈ s d) (hz : s z ∈ s d) :
    (opM i d x y z).eval belongs s ↔ s z = op i (s x) (s y) := by
  simp only [opM,eval_all,evalEquiv,eval_mem,add_some,add_none]
  constructor
  · intro h
    apply ZFSet.ext
    intro p
    rw [op_mem]
    by_cases b : p ∈ s d
    · exact (h p b).trans (evalRaw _ _ _ _ _ _ H hx)
    · exact ⟨fun e => (b (H.down hz e)).elim,fun e => (b (contained H hx hy i e)).elim⟩
  · intro h p _
    rw [h,evalRaw i (some d) (some x) (some y) none (add s p) H hx]
    exact op_mem i
end Singular.Godel
