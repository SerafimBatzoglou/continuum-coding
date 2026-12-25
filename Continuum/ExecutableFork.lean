import Continuum.ExecutableAddresses

/-! # One nonterminal tree request as a function of its six subformulas -/

namespace Continuum.FiniteHeight.Tower.Executable
open Language Syntax

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {α : Type} {m i n : ℕ} {Γ : Type 1} {C : Context m Γ}

noncomputable def sampleFork (a : α) (f : Fin 3 → Bool → Existential (Four α)) :
    Existential α := by
  let C := blank 0 α
  let r := Trees.Rep (le_refl (base 0))
  let t := Trees.Named.fresh C (le_refl (base 0))
  let A := C.extend r
  let l := coord (le_refl 0)
  let d : C.Ref (fun _ => top 0) := ref a
  let D := Codec.domain le_rfl (d.extend r)
  let x := (A.last l).up l
  let y := (A.bind l).last l
  let u := (t.up l).up l
  let c := ((d.extend r).up l).up l
  let b := fun k => u.bit c k (fun z => z.1.2) Prod.snd x y
  let g (k : Fin 3) := each₂ (p := fun _ _ _ => True) D (Context.byBit
    (p := fun _ _ => True) (b k) (fun s => ⟨f k s,fun z => z.1.1.1.elim⟩))
  let body := Context.threeAll (p := fun _ _ => ∀ _ _ : Points 0, True) g
  exact (Trees.someTree le_rfl d (fun _ T => (∀ _ : Fin 3, ∀ _ _ : Points 0, True) ∧ T.HasBranch)
    (body.and (t.branch (d.extend r)))).formula

def fork (a : α) (f : Fin 3 → Bool → Existential (Four α)) : Existential α :=
  specializeSyntax% sampleFork a f

end Continuum.FiniteHeight.Tower.Executable
