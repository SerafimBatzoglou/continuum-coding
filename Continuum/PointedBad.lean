module

public import Continuum.PointedValid

/-! # Existential witnesses for the two failures of a pointed code -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Pointed
open Cardinal Language Template
variable {m : ℕ} {Γ : Type 1} {C : Context m Γ}
variable {a b d : Γ → V m}

def failsExt (k : C.Ref (fun _ => top m)) (r : C.Ref a) :
    C.Bounded (fun γ => ∃ i j, i ≠ j ∧ ∀ z, Q (a γ) z i ↔ Q (a γ) z j) := by
  let i := (C.last point).up point
  let j := (C.bind point).last point
  let z := ((C.bind point).bind point).last point
  let t := ((r.up point).up point).up point
  let pred := (t.link z (i.up point)).iff (t.link z (j.up point))
  let K := domain k
  exact K.ex ((K.up point).ex (((i.eq j).neg.congr
    (fun _ => not_congr point_inj.eq_iff)).and (((K.up point).up point).all pred)))

def Path (r f : V m) : Prop :=
  (∀ n, ∃ i, Checks.Link mem f (nat n) (point i)) ∧
  ∀ n i j, Checks.Link mem f (nat n) (point i) →
    Checks.Link mem f (nat (n+1)) (point j) → Q r j i

theorem path_iff (r : V m) :
    (∃ f, Path r f) ↔ ∃ g : ℕ → Points m, ∀ n, Q r (g (n+1)) (g n) := by
  constructor
  · rintro ⟨f,dom,step⟩
    choose g hg using dom
    exact ⟨g,fun n => step n _ _ (hg n) (hg (n+1))⟩
  · rintro ⟨g,h⟩
    obtain ⟨f,hf⟩ := Codec.natural.relation_onto (Codec.ordinal (le_refl (base m)))
      (fun n i => g n = i)
    have link (n i) : Checks.Link mem f (nat n) (point i) ↔ g n = i :=
      Iff.of_eq (congrFun (congrFun hf n) i)
    refine ⟨f,fun n => ⟨_,(link n _).mpr rfl⟩,?_⟩
    intro n i j hi hj
    rw [← (link _ _).mp hi,← (link _ _).mp hj]
    exact h n

def omega (C : Context m Γ) : C.Term (fun _ => zeroHeight m) :=
  ⟨(⟨Matrix.omega none,fun _ => (Matrix.eval_omega ..).trans (omega_iff _)⟩ :
    (C.bind id).Bounded (fun z => z.2 = zeroHeight m)).code⟩

def pathCode (k : C.Ref (fun _ => top m)) (o : C.Ref (fun _ => zeroHeight m))
    (r : C.Ref a) (f : C.Ref b) : C.Code (fun γ => Path (a γ) (b γ)) := by
  let N : C.Domain nat := Codec.naturals o
  let K := domain k
  let n := C.last nat
  let g := f.up nat
  let D := C.bind nat
  let dom := N.all ((K.up nat).ex ((g.up point).link (n.up point) (D.last point)))
  let p := fun z : Γ × ℕ => nat (height := m) (z.2+1)
  have sn : D.Term p := n.term.successor fun _ y => by
    unfold p nat
    simp only [← Order.succ_eq_add_one]
    exact Context.Term.ord_succ _
  let E := D.given p
  let B := domain ((k.up nat).keep p)
  let i := (E.last point).up point
  let j := (E.bind point).last point
  let t := ((g.keep p).up point).up point
  let l := (((r.up nat).keep p).up point).up point
  let first := t.link (((n.keep p).up point).up point) i
  let next := t.link (((D.known p).up point).up point) j
  let each := B.all ((B.up point).all (first.imp (next.imp (l.link j i))))
  exact dom.code.and (N.each (sn.use each.code))

def badCode (k : C.Ref (fun _ => top m)) (r : C.Ref a) :
    C.Code (fun γ => Bad (Q (a γ))) := by
  let p := fun _ : Γ => zeroHeight m
  let D := C.given p
  let f := pathCode ((k.keep p).up id) ((C.known p).up id)
    ((r.keep p).up id) (D.last id)
  exact (failsExt k r).code.or (((omega C).use (Context.any f)).congr fun γ => path_iff (a γ))

end Continuum.FiniteHeight.Pointed
end
