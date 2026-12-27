import SingularLiteralGraph
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Sentence
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

inductive Input where
  | lvl (n : Fin 3)
  | levels
  | apex
  | block
  | result

abbrev Quiz := Ask ⊕ Bool
abbrev Out := Reply ⊕ Bool

def stages {X : Type*} (q : Quiz → X) : Fin 3 → X :=
  ![q (.inl .o),q (.inr false),q (.inr true)]

def args {X : Type*} (c : Fin 3 → X) (s k b x : X) : Input → X
  | .lvl n => c n
  | .levels => s
  | .apex => k
  | .block => b
  | .result => x

def call {X : Type*} (q : Quiz → X) (b x w : X) : Option Input → X :=
  Language.Matrix.add (args (stages q) (q (.inl .s)) (q (.inl .k)) b x) w

def core : Existential Input :=
  Literal.graph Input.lvl .levels .apex .block .result

def trial (q : Quiz → α) : Language.Matrix α :=
  let o := q (.inl .o)
  let s := q (.inl .s)
  let u := q (.inl .u)
  let b := q (.inr false)
  let d := q (.inr true)
  (guardM o s (q (.inl .k)) u).and
    ((Language.Matrix.mem b s).and ((Language.Matrix.mem d s).and
      ((stepM u o b).and (stepM u b d))))

def read (f : Existential Input) (q : Quiz → α) (b x w : α) : Language.Matrix α :=
  (Language.Matrix.ordinal b).and ((Language.Matrix.subset x (q (.inl .k))).and
    (f.check.rename (call q b x w)))

def task (f : Existential Input) (q : Quiz → α) (p : Out → α) : Language.Matrix α :=
  let o := q (.inl .o)
  let k := q (.inl .k)
  let x := q (.inl .x)
  let b := q (.inl .b)
  let z := p (.inl .real)
  let fresh := (Language.Matrix.subset z o).and (Language.Matrix.mem z (q (.inl .collection))).neg
  let hit := (Language.Matrix.subset x k).imp
    (read f q (p (.inl .index)) x (p (.inl .witness)))
  let full := (Language.Matrix.ordinal b).imp (read f q b (p (.inr false)) (p (.inr true)))
  let same := ((read f q b x (q (.inl .w))).and (read f q b (q (.inl .y)) (q (.inl .v)))).imp
    (Language.Matrix.eq x (q (.inl .y)))
  (trial q).imp ((escapeM (q (.inl .s)) (p (.inl .escape))).or
    (fresh.and (hit.and (full.and same))))

def compile (f : Existential Input) : PiTwo Quiz Out := ⟨task f Sum.inl Sum.inr⟩

def sigma : PiTwo Quiz Out := compile core

theorem call_comp {X Y : Type*} (g : X → Y) (q : Quiz → X) (b x w : X) :
    g ∘ call q b x w = call (g ∘ q) (g b) (g x) (g w) := by
  funext i
  rcases i with _|(_|_|_|_|_)
  · rfl
  · rename_i n
    fin_cases n <;> rfl
  all_goals rfl

end Singular.Signal.Sentence
end
