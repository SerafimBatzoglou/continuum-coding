import SingularInstructions
noncomputable section
namespace Singular.Ranks
open Continuum Language Godel Syntax Cardinal Ordinal

def Ready (i : Z) (q : Q) := q.x ∈ i ∧ q.y ∈ i ∧ ¬ q.a = Num 10
def Step (e H F i : Z) (q : Q) (z : Z) :=
  (Ready i q → ∃ u ∈ H, ∃ v ∈ H, pr q.x u ∈ F ∧ pr q.y v ∈ F ∧
    ∃ j, Tag q.a j ∧ Calc j H u v z) ∧
  (¬Ready i q → ∃ t ∈ H, StageTest e q.x z t)

def History (δ e H F : Z) (G : Q) :=
  (∀ i ∈ δ, ∃ z ∈ H, pr i z ∈ F) ∧
  ∀ i ∈ δ, All δ fun q => Line G i q → ∀ z ∈ H, pr i z ∈ F → Step e H F i q z

def Program (δ e H F : Z) (G : Q) :=
  δ.IsOrdinal ∧ e = Num 0 ∧ House H ∧ Ranking δ G ∧ History δ e H F G

variable {W : Type 1} {α : Type} {v : Env W α} {q : W → Q} {d a h f i x y z : W → Z}

theorem synReady (k : Term v i) (t : Arguments v q) :
    Built v (fun w => Ready (i w) (q w)) := by
  obtain ⟨a,_,x,y⟩ := t
  exact both (relMem x k) (both (relMem y k) (no (synNum 10 a)))

theorem synStage (k : Term v a) (b : Term v x) (l : Term v y) (s : Term v z) :
    Built v (fun w => StageTest (a w) (x w) (y w) (z w)) :=
  synFour _ k b l s

theorem synCalc (j : Op) (k : Term v h) (b : Term v x) (l : Term v y) (s : Term v z) :
    Built v (fun w => Calc j (h w) (x w) (y w) (z w)) :=
  synFour _ k b l s

theorem synStep (e : Term v a) (H : Term v h) (F : Term v f) (k : Term v i)
    (t : Arguments v q) (b : Term v z) :
    Built v (fun w => Step (a w) (h w) (f w) (i w) (q w) (z w)) := by
  unfold Step
  apply both
  · apply implies (synReady k t)
    obtain ⟨l,_,u,n⟩ := t
    apply Syntax.one H
    apply Syntax.one
    · buildMatrix
    apply both
    · buildMatrix
    apply both
    · buildMatrix
    apply someOp (last _)
    intro j
    apply both
    · apply synTag
      buildMatrix
    · apply synCalc <;> buildMatrix
  · apply implies (no (synReady k t))
    obtain ⟨_,_,u,_⟩ := t
    apply Syntax.one H
    apply synStage <;> buildMatrix

theorem synHouse (k : Term v h) : Built v (fun w => House (h w)) := by
  obtain ⟨i,c⟩ := k
  refine ⟨houseM i,fun w => ?_⟩
  rw [evalHouse,c]

set_option maxHeartbeats 800000 in
theorem synHistory (δ : Term v d) (e : Term v a) (H : Term v h) (F : Term v f)
    (g : Arguments v q) : Built v (fun w => History (d w) (a w) (h w) (f w) (q w)) := by
  obtain ⟨a₁,b₁,x₁,y₁⟩ := g
  unfold History
  repeat' first | apply synStep | quadStep

theorem synProgram (δ : Term v d) (e : Term v a) (H : Term v h) (F : Term v f)
    (g : Arguments v q) : Built v (fun w => Program (d w) (a w) (h w) (f w) (q w)) :=
  both (relOrd δ) (both (synNum _ e) (both (synHouse H)
    (both (synRanking δ g) (synHistory δ e H F g))))

end Singular.Ranks
end
