import OmegaAD.DecodedOrder

/-! The exact two-step comparison for a pair of arbitrary mixtures.
An active reading is the pullback of the actual order with one added
weakest element. The actual conditions embed densely. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value OmegaAD.Spec OmegaAD.Tree Neutral.Long

variable {P X : Type} [Preorder P] {A : Value P} {R : Rel P}

def mixed (C : Code A R) (a b : Option J) : Value P :=
  ⨅ x, ⨅ y, (((C.name a).val x) ⊓ ((C.name b).val y))ᶜ ⊔ (system A R).le x y

theorem mixed_order (C : Code A R) (p q : P × Option J) :
    C.order.le p q ↔ p.1 ≤ q.1 ∧ (mixed C p.2 q.2).atCond p.1 := by
  simp only [mixed,all_at,imp_at]
  exact ⟨fun h => ⟨h.1,fun x y r k t => h.2 r k x y t.1 t.2⟩,
    fun h => ⟨h.1,fun r k x y u v => h.2 x y r k ⟨u,v⟩⟩⟩

def addTop {T : Ground} : Option (Cond T) → Option (Cond T) → Prop
  | _, none => True
  | none, some _ => False
  | some p, some q => p ≤ q

structure Exact (T : Ground) (X : Type) (le : X → X → Prop) (w : X) where
  eval : X → Option (Cond T)
  represent : Cond T → X
  blank : eval w = none
  right : ∀ p, eval (represent p) = some p
  full : Function.Surjective eval
  order : ∀ x y, le x y ↔ addTop (eval x) (eval y)
  embed : ∀ p q, le (represent p) (represent q) ↔ p ≤ q
  dense : ∀ x, ∃ p, le (represent p) x
  compat : ∀ p q, (∃ x, le x (represent p) ∧ le x (represent q)) ↔ Compatible p q

theorem Presents.exact {T : Ground} {le : X → X → Prop} {w : X} {f : X → Cond T → Prop}
    (h : Presents T X le w f) : Nonempty (Exact T X le w) := by
  classical
  choose r hr using h.full
  let g (x : X) := if k : ∃ p, f x p then some k.choose else none
  have eq (x : X) (p : Cond T) : g x = some p ↔ f x p := by
    unfold g
    split
    next k =>
      exact ⟨fun e => Option.some.inj e ▸ k.choose_spec,
        fun t => congrArg some (h.unique _ _ _ k.choose_spec t)⟩
    next k => exact iff_of_false (fun e => by cases e) (fun t => k ⟨p,t⟩)
  have absent (x : X) (d : g x = Option.none) (p : Cond T) (t : f x p) : False := by
    have k := (eq x p).mpr t
    rw [d] at k
    cases k
  have zero : g w = Option.none := dite_eq_right (not_exists.mpr h.empty)
  have right (p : Cond T) := (eq _ _).mpr (hr p)
  have ord (x y) : le x y ↔ addTop (g x) (g y) := by
    rw [h.order]
    cases ey : g y with
    | none => exact iff_of_true (fun q t => (absent _ ey q t).elim) trivial
    | some q =>
      have t := (eq y q).mp ey
      constructor
      · intro z
        obtain ⟨p,l,v⟩ := z q t
        rw [(eq x p).mpr v]
        exact l
      intro a u v
      cases h.unique y q u t v
      cases ex : g x with
      | none => rw [ex] at a; exact False.elim a
      | some p => rw [ex] at a; exact ⟨p,a,(eq x p).mp ex⟩
  have em (p q) : le (r p) (r q) ↔ p ≤ q := by rw [ord,right,right]; rfl
  refine ⟨⟨g,r,zero,right,?_,ord,em,?_,?_⟩⟩
  · rintro (_|q)
    · exact ⟨_,zero⟩
    exact ⟨_,right q⟩
  · intro x
    cases ex : g x with
    | none => exact ⟨Cond.start T,(ord ..).mpr (by rw [ex]; trivial)⟩
    | some p => exact ⟨p,(ord ..).mpr (by rw [ex,right]; exact le_rfl)⟩
  · intro p q
    constructor
    · rintro ⟨x,e,k⟩
      obtain ⟨z,l,v⟩ := (h.order _ _).mp e p (hr p)
      obtain ⟨b,j,u⟩ := (h.order _ _).mp k q (hr q)
      cases h.unique _ _ _ v u
      exact ⟨_,l,j⟩
    rintro ⟨x,a,b⟩
    exact ⟨_,(em ..).mpr a,(em ..).mpr b⟩

end OmegaAD.CS
