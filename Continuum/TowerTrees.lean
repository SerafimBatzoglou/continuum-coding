module

public import Continuum.TowerTables

/-! # Expanding a tree request by structural recursion on the remaining heights -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal

variable {m i : ℕ}

namespace Syntax
open Tuple
variable {Γ : Type 1} {C : Context m Γ}

def upper (d : C.Ref (fun _ => top m))
    {Q : Γ → Tab m} (q : Tables.Named le_rfl C Q)
    (j : Γ → Index m) (w : C.Term (fun γ => idx (j γ)))
    {U : Γ → Tree m} (u : Trees.Named le_rfl C U) :
    C.Code (fun γ => Upper (Q γ) (j γ) (U γ)) := by
  let D := Codec.domain le_rfl d
  let x := (C.last point).up point
  let y := (C.bind point).last point
  let t := (u.up point).up point
  let p := (q.up point).up point
  let d' := (d.up point).up point
  apply Context.threeAll
  intro k
  apply each₂ D
  exact read p d' (fun z => predicate m (j z.1.1,k,z.1.2,z.2))
    (upperCode d' (fun z => j z.1.1) ((w.up point).up point)
      k (fun z => z.1.2) Prod.snd x.term y.term)
    (fun z => (U z.1.1).bit k z.1.2 z.2) (t.bit d' k (fun z => z.1.2) Prod.snd x y)

def cert (t i : ℕ) (e : i+t = m) {Γ : Type 1} {C : Context m Γ}
    (c : Cards C) {P : Γ → Tab m} (p : Tables.Named le_rfl C P)
    (j : Γ → Index m) (w : C.Term (fun γ => idx (j γ))) :
    C.Code (fun γ => Cert (P γ) t i e (j γ)) := by
  let d := c m le_rfl
  cases t with
  | zero =>
    let R := Trees.Rep (le_refl (base m))
    let u := Trees.Named.fresh C (le_refl (base m))
    exact Trees.someTree le_rfl d (fun γ U => Upper (P γ) (j γ) U ∧ U.HasBranch)
      ((upper (d.extend R) (p.extend R) (fun z => j z.1) (w.extend R) u).and
        (u.branch (d.extend R)))
  | succ t =>
    have h : i ≤ m := by omega
    have e' : i+1+t = m := by omega
    let l := coord h
    let R := Trees.Rep (mono h)
    let u := Trees.Named.fresh C (mono h)
    let a := c i h
    let A := C.extend R
    let D := Codec.domain (mono h) (a.extend R)
    let x := (A.last l).up l
    let y := (A.bind l).last l
    let c' := Cards.up (Cards.up (Cards.extend c R) l) l
    let p' := ((p.extend R).up l).up l
    let w' := ((w.extend R).up l).up l
    let u' := (u.up l).up l
    refine Trees.someTree (mono h) a (fun γ U => (∀ k x y,
      Cert (P γ) t (i+1) e' (between h (j γ,k,x,y,U.bit k x y))) ∧ U.HasBranch)
      (Context.Code.and ?_ (u.branch (a.extend R)))
    apply Context.threeAll
    intro k
    apply each₂ D
    let b := u'.bit (c' i h) k (fun z => z.1.2) Prod.snd x y
    refine Context.byBit (p := fun z s => Cert (P z.1.1.1) t (i+1) e'
      (between h (j z.1.1.1,k,z.1.2,z.2,s))) b (fun s => ?_)
    exact cert t (i+1) e' c' p' (fun z => between h (j z.1.1.1,k,z.1.2,z.2,s))
      (betweenCode h (c' m le_rfl) (fun z => j z.1.1.1) w' k (fun z => z.1.2)
        Prod.snd x.term y.term s)

end Syntax
end Continuum.FiniteHeight.Tower
end
