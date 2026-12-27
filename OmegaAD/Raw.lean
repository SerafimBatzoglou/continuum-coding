import OmegaAD.Reduction
import Continuum.OrdinalBinders
import Continuum.Ambient

/-! The raw language is first-order on the literal ordinal. Every quantifier
lowers to a bounded one. The external ports are free variables, never symbols
for new parameters. Only A and κ remain free in the final universal closure. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Cardinal Language Value
open Language.Matrix (add)

inductive Aux where
  | y | left | right | odds | jump | finite
  deriving DecidableEq

inductive Port where
  | height
  | set
  | u (i : Aux)
  deriving DecidableEq

instance : Fintype Aux where
  elems := {.y,.left,.right,.odds,.jump,.finite}
  complete := by intro i; cases i <;> simp

instance : Fintype Port where
  elems := insert .height (insert .set (Finset.univ.image Port.u))
  complete := by intro i; cases i <;> simp

structure World where
  P : Type
  inst : Preorder P
  unary : Port → I → @Value P inst
  binary : Port → I → I → @Value P inst

attribute [instance] World.inst

inductive Raw : Type → Type 1 where
  | eq {α} (x y : α) : Raw α
  | lt {α} (x y : α) : Raw α
  | mem {α} (R : Port) (x : α) : Raw α
  | link {α} (R : Port) (x y : α) : Raw α
  | neg {α} (f : Raw α) : Raw α
  | and {α} (f g : Raw α) : Raw α
  | all {α} (f : Raw (Option α)) : Raw α

namespace Raw
variable {α β : Type}
def eval (w : World) : {α : Type} → Raw α → (α → I) → Value w.P
  | _, .eq x y, v => const w.P (v x = v y)
  | _, .lt x y, v => const w.P (v x < v y)
  | _, .mem R x, v => w.unary R (v x)
  | _, .link R x y, v => w.binary R (v x) (v y)
  | _, .neg f, v => (eval w f v)ᶜ
  | _, .and f g, v => eval w f v ⊓ eval w g v
  | _, .all f, v => ⨅ x, eval w f (add v x)

def rename : {α β : Type} → (α → β) → Raw α → Raw β
  | _, _, e, .eq x y => .eq (e x) (e y)
  | _, _, e, .lt x y => .lt (e x) (e y)
  | _, _, e, .mem R x => .mem R (e x)
  | _, _, e, .link R x y => .link R (e x) (e y)
  | _, _, e, .neg f => .neg (rename e f)
  | _, _, e, .and f g => .and (rename e f) (rename e g)
  | _, _, e, .all f => .all (rename (Option.map e) f)

theorem rename_eval (w : World) (f : Raw α) (e : α → β) (v : β → I) :
    (f.rename e).eval w v = f.eval w (v ∘ e) := by
  induction f generalizing β with
  | all f ih =>
    simp only [rename,eval,ih]
    apply iInf_congr
    intro x
    have h : add v x ∘ Option.map e = add (v ∘ e) x := by
      funext i; cases i <;> rfl
    rw [h]
  | _ => simp_all only [rename,eval,Function.comp_apply]

def lower : {α β : Type} → Raw α → (Port → β) → (α → β) → Language.Matrix β
  | _, _, .eq x y, _, e => .eq (e x) (e y)
  | _, _, .lt x y, _, e => .mem (e x) (e y)
  | _, _, .mem R x, g, e => .mem (e x) (g R)
  | _, _, .link R x y, g, e => Language.Matrix.link (g R) (e x) (e y)
  | _, _, .neg f, g, e => .neg (lower f g e)
  | _, _, .and f h, g, e => .and (lower f g e) (lower h g e)
  | _, _, .all f, g, e => .all (g .height) (lower f (some ∘ g) (Option.map e))

def matrix (f : Raw Empty) := f.lower id Empty.elim

end Raw
end OmegaAD.Logic
