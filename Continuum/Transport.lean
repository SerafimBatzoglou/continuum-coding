module

public import Continuum.Labels

/-! # Transport of the induced labels on three supports -/

@[expose] public section
namespace Continuum.Labels
open Set
variable {V W D : Type} {z : V → Mu → Mu} {w : W → Mu → Mu}
  {x y u : V} {a b v : W} {δ : Mu} {i : Mu}

def Apart (z : V → Mu → Mu) (δ : Mu) (x y u : V) : Prop :=
  ∃ ν < δ, ¬ (z x ν = z y ν ∧ z x ν = z u ν)

def Aligned (z : V → Mu → Mu) (w : W → Mu → Mu) (δ : Mu) (x y u : V) (a b v : W) : Prop :=
  ∀ ν < δ, z x ν = w a ν ∧ z y ν = w b ν ∧ z u ν = w v ν

theorem Aligned.symm (h : Aligned z w δ x y u a b v) : Aligned w z δ a b v x y u :=
  fun ν hν => ⟨(h ν hν).1.symm, (h ν hν).2.1.symm, (h ν hν).2.2.symm⟩

theorem Aligned.apart (h : Aligned z w δ x y u a b v) (s : Apart z δ x y u) :
    Apart w δ a b v := by
  obtain ⟨ν, hν, no⟩ := s
  obtain ⟨ex, ey, eu⟩ := h ν hν
  exact ⟨ν, hν, by rwa [← ex, ← ey, ← eu]⟩

theorem Apart.early (s : Apart z δ x y u) {ν : Mu} (t : Together z ν x y u) : ν < δ := by
  obtain ⟨η, hη, no⟩ := s
  exact lt_of_le_of_lt (le_of_not_gt (fun gt => no (t η gt))) hη

theorem Aligned.together (h : Aligned z w δ x y u a b v) (s : Apart z δ x y u)
    {ν : Mu} (t : Together z ν x y u) : Together w ν a b v := by
  intro η hη
  obtain ⟨ex, ey, eu⟩ := h η (hη.trans (s.early t))
  rw [← ex, ← ey, ← eu]
  exact t η hη

theorem Aligned.free (h : Aligned z w δ x y u a b v) (s : Apart z δ x y u)
    (edge : Free (Tags.G i) z x y u) : Free (Tags.G i) w a b v := by
  obtain ⟨ν, t, e⟩ := edge
  obtain ⟨ex, ey, eu⟩ := h ν (s.early t)
  exact ⟨ν, h.together s t, by rwa [← ex, ← ey, ← eu]⟩

/-- If the position numbers agree throughout, both triples must be free.
Otherwise the aligned prefixes already give the split and its three labels. -/
theorem transport {t : V → Mu} {r : W → Mu}
    (inj : Function.Injective z) (inj' : Function.Injective w)
    (dx : Distinct x y u) (da : Distinct a b v)
    (tx : t x = r a) (ty : t y = r b) (tu : t u = r v)
    (h : Aligned z w δ x y u a b v)
    (alt : Apart z δ x y u ∨ (Free (Tags.G (t x)) z x y u ∧ Free (Tags.G (r a)) w a b v)) :
    label t z {x,y,u} = label r w {a,b,v} := by
  by_cases eqy : t y = t x
  case neg =>
    rw [mixed_label t z (x := y) (y := x) (by simp) (by simp) eqy,
        mixed_label r w (x := b) (y := a) (by simp) (by simp) (by rwa [← tx, ← ty])]
  by_cases equ : t u = t x
  case neg =>
    rw [mixed_label t z (x := u) (y := x) (by simp) (by simp) equ,
        mixed_label r w (x := v) (y := a) (by simp) (by simp) (by rwa [← tx, ← tu])]
  rw [← tx] at alt
  have free (p : Free (Tags.G (t x)) z x y u) (q : Free (Tags.G (t x)) w a b v) :
      label t z {x,y,u} = label r w {a,b,v} :=
    (free_label t z rfl p).trans (free_label r w tx.symm q).symm
  rcases alt with apart | ⟨p,q⟩
  · by_cases yes : Free (Tags.G (t x)) z x y u
    · exact free yes (h.free apart yes)
    have no := mt (h.symm.free (h.apart apart)) yes
    obtain ⟨ν, e, f, le⟩ := nonfree_label t z inj rfl eqy equ dx yes
    obtain ⟨η, e', f', le'⟩ := nonfree_label r w inj' tx.symm
      (ty.symm.trans eqy) (tu.symm.trans equ) da no
    have eq : ν = η := le_antisymm
      (le_of_not_gt (fun gt => f' (h.together apart e _ gt)))
      (le_of_not_gt (fun gt => f (h.symm.together (h.apart apart) e' _ gt)))
    rw [le, le', eq]
  · exact free p q

/-- A common numbering of the union of three supports. The map pos
forgets which of the three copies was used. Root positions occur only
once, so the last field is needed only for coincident petal positions. -/
structure Numbered {P : Type} (pos : D → P) (tag : V → Mu)
    (z : V → Mu → Mu) (δ : Mu) (e : D ↪ V) : Prop where
  separate : ∀ x y, pos x ≠ pos y → ∃ ν < δ, z (e x) ν ≠ z (e y) ν
  same : ∀ x y u, Distinct x y u → pos x = pos y → pos x = pos u →
    Free (Tags.G (tag (e x))) z (e x) (e y) (e u)

variable {P : Type} {pos : D → P} {t : V → Mu} {r : W → Mu} {f : D ↪ V} {g : D ↪ W}

theorem Numbered.preserve (hf : Numbered pos t z δ f) (hg : Numbered pos r w δ g)
    (inj : Function.Injective z) (inj' : Function.Injective w)
    (tags : ∀ x, t (f x) = r (g x)) (aligned : ∀ x ν, ν < δ → z (f x) ν = w (g x) ν)
    {s : Set D} (hs : s.ncard = 3) : label t z (f '' s) = label r w (g '' s) := by
  obtain ⟨x, y, u, xy, xu, yu, rfl⟩ := ncard_eq_three.mp hs
  simp only [image_insert_eq, image_singleton]
  apply transport inj inj'
    ⟨f.injective.ne xy, f.injective.ne xu, f.injective.ne yu⟩
    ⟨g.injective.ne xy, g.injective.ne xu, g.injective.ne yu⟩
    (tags _) (tags _) (tags _) (δ := δ)
    (fun ν h => ⟨aligned _ ν h, aligned _ ν h, aligned _ ν h⟩)
  by_cases a : pos x = pos y
  · by_cases b : pos x = pos u
    · exact Or.inr ⟨hf.same _ _ _ ⟨xy,xu,yu⟩ a b, hg.same _ _ _ ⟨xy,xu,yu⟩ a b⟩
    · obtain ⟨ν, hν, ne⟩ := hf.separate _ _ b
      exact Or.inl ⟨ν, hν, fun h => ne h.2⟩
  · obtain ⟨ν, hν, ne⟩ := hf.separate _ _ a
    exact Or.inl ⟨ν, hν, fun h => ne h.1⟩

end Continuum.Labels
