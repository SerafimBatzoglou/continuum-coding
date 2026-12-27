import OmegaAD.PureBook

/-! Evaluation of the whole alphabet, including invalid labels.
Invalid labels and the blank letter all denote the formal weakest
condition. On an inactive region the quotient is trivial. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Set OmegaAD.Tree OmegaAD.Spec Neutral.Long
variable {T : Ground} {P : Type} [Preorder P] {A : Value P} {R : Rel P}

theorem compare_blank (A : Value P) (R : Rel P) (x : CS.Label P) :
    (system A R).le x none = ⊤ :=
  Value.ext fun _ => iff_of_true ((system A R).high _ _) trivial

theorem compare_missing (A : Value P) (R : Rel P) (y : Sheet P) :
    (system A R).le none (some y) = (A ⊓ Truth.ready R y)ᶜ := by
  apply Value.ext
  intro p
  constructor
  · intro h q k u
    obtain ⟨_,_,_,t,_⟩ := h q k y ⟨rfl,u.1,Truth.ready_at.mp u.2⟩
    exact Option.some_ne_none _ t.1.symm
  · rintro h q k z ⟨e,b,w⟩
    obtain rfl := Option.some.inj e
    exact (h q k ⟨b,Truth.ready_at.mpr w⟩).elim

theorem compare_present (A : Value P) (R : Rel P) (x y : Sheet P) :
    (system A R).le (some x) (some y) =
    (A ⊓ Truth.ready R y)ᶜ ⊔ (A ⊓ (Truth.ready R x ⊓ Truth.refines x y)) := by
  apply Value.ext
  intro p
  rw [imp_at]
  constructor
  · intro h q k t
    apply Value.regular
    intro s l
    obtain ⟨r,e,z,w,b⟩ := h s (l.trans k) y
      ⟨rfl,Value.down _ l t.1,(Truth.ready_at.mp t.2).down l⟩
    obtain rfl := Option.some.inj w.1
    exact ⟨r,e,w.2.1,Truth.ready_at.mpr w.2.2,Truth.refines_at.mpr b⟩
  · rintro h q k z ⟨e,b,w⟩
    obtain rfl := Option.some.inj e
    have t := h q k ⟨b,Truth.ready_at.mpr w⟩
    exact ⟨q,le_rfl,x,⟨rfl,t.1,Truth.ready_at.mp t.2.1⟩,Truth.refines_at.mp t.2.2⟩

variable {act : Value Unit} {rel : Rel Unit}

theorem idle (off : ¬act.atCond ()) (x y : CS.Label Unit) :
    ((system act rel).le x y).atCond () := by
  rintro ⟨⟩ _ _ h
  exact (off h.2.1).elim

def interprets (T : Ground) (u : CS.Label Unit) (p : Cond T) :=
  u = some (checkSheet p)

theorem active_order (on : act.atCond ()) (T : Ground) (x y : CS.Label Unit) :
    ((system act (T.name Unit)).le x y).atCond () ↔
      ∀ q : Cond T, interprets T y q → ∃ p ≤ q, interprets T x p := by
  constructor
  · intro h q e
    obtain ⟨⟨⟩,_,u,k,d⟩ := h () le_rfl _ ⟨e,on,ready_check q⟩
    obtain ⟨p,rfl⟩ := (ready_iff u).mp k.2.2
    exact ⟨p,(refines_iff _ _).mp d,k.1⟩
  · rintro h ⟨⟩ _ u k
    obtain ⟨q,rfl⟩ := (ready_iff u).mp k.2.2
    obtain ⟨p,l,t⟩ := h q k.1
    exact ⟨(),le_rfl,_,⟨t,on,ready_check p⟩,(refines_iff _ _).mpr l⟩

structure Presents (T : Ground) (X : Type) (le : X → X → Prop) (w : X)
    (f : X → Cond T → Prop) : Prop where
  unique : ∀ x p q, f x p → f x q → p = q
  empty : ∀ p, ¬f w p
  full : ∀ p, ∃ x, f x p
  order : ∀ x y, le x y ↔ ∀ q, f y q → ∃ p ≤ q, f x p

theorem presents (on : act.atCond ()) (T : Ground)
    {X : Type} {f : X → CS.Label Unit} {w : X}
    (empty : f w = none) (surj : Function.Surjective f) :
    Presents T X (fun x y => ((system act (T.name Unit)).le (f x) (f y)).atCond ())
      w (fun x => interprets T (f x)) := by
  refine ⟨fun _ _ _ h k => checkSheet_inj T (Option.some.inj (h.symm.trans k)),?_,?_,
    fun x y => active_order on T (f x) (f y)⟩
  · exact fun _ h => Option.some_ne_none _ (h.symm.trans empty)
  · exact fun p => surj (some (checkSheet p))

end OmegaAD.CS
