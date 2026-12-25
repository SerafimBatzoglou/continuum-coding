module

public import Continuum.Forest

/-! # Section 2.2. Copies are paths with the required bits. -/

@[expose] public section
namespace Continuum

abbrev Seq := ℕ → Bool

def spine (t : Seq) : Forest ℕ where
  level := id
  bit := t
  child a b := b = a + 1
  next_level _ _ h := h
  parent _ _ _ h₁ h₂ := Nat.succ.inj (h₁.symm.trans h₂)

def pattern (t : Seq) := Hub.J (spine t).Adj

instance (t : Seq) : Nonempty (spine t).Point := ⟨(spine t).root 0⟩

theorem spine_rich (t : Seq) : Rich (spine t).Adj := by
  intro s hs
  let r := (spine t).root
  have hr : Function.Injective r := fun _ _ h => congrArg Sigma.fst h
  have hr' : Function.Injective (fun i => r (i+1)) := hr.comp Nat.succ_injective
  obtain ⟨n, hn⟩ := ((hs.preimage hr.injOn).union (hs.preimage hr'.injOn)).exists_notMem
  exact ⟨r n, r (n+1), fun h => hn (Or.inl h), fun h => hn (Or.inr h),
    hr.ne (Nat.ne_of_lt (Nat.lt_succ_self n)), Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)⟩

namespace Forest
variable {V : Type*} (F : Forest V)

def Path (t : Seq) : Prop :=
  ∃ g : ℕ → V, (∀ n, F.level (g n) = n) ∧ (∀ n, F.bit (g n) = t n) ∧
    ∀ n, F.child (g n) (g (n+1))

theorem decode_len {t : Seq} {n : ℕ} {v : V} (he : (spine t).len n = F.len v) :
    F.level v = n ∧ F.bit v = t n := by
  change 5 + 2 * n + (t n).toNat = 5 + 2 * F.level v + (F.bit v).toNat at he
  cases ht : t n <;> cases hb : F.bit v <;> simp [ht, hb] at he ⊢ <;> omega

theorem read_roots {t : Seq} {f : (spine t).Point → F.Point}
    (inj : Function.Injective f) (edges : ∀ x y, (spine t).Adj x y → F.Adj (f x) (f y)) :
    let g := fun n => (f ((spine t).root n)).1
    (∀ n, F.level (g n) = n) ∧ (∀ n, F.bit (g n) = t n) ∧
      ∀ n, F.child (g n) (g (n+1)) := by
  let g := fun n => (f ((spine t).root n)).1
  have bits (n : ℕ) : F.level (g n) = n ∧ F.bit (g n) = t n := by
    let ring := fun i : Fin ((spine t).len n) => (⟨n, i⟩ : (spine t).Point)
    have hr : Function.Injective ring := by
      intro i j e
      exact eq_of_heq (Sigma.mk.inj e).2
    apply F.decode_len
    exact F.cycle_length (le_trans (by decide : 3 ≤ 5) ((spine t).len_ge n))
      (inj.comp hr) (fun i => edges _ _ (Or.inl rfl))
  refine ⟨fun n => (bits n).1, fun n => (bits n).2, ?_⟩
  intro n
  have ne : g n ≠ g (n+1) := by
    intro he
    have bad := congrArg F.level he
    rw [(bits n).1, (bits (n+1)).1] at bad
    omega
  have e := F.cross (edges ((spine t).root n) ((spine t).root (n+1))
    (Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩))) ne
  rcases e.2.2 with h | h
  · exact h
  · have bad := F.next_level (g (n+1)) (g n) h
    rw [(bits n).1, (bits (n+1)).1] at bad
    omega

theorem path_of_graphCopy {t : Seq} (h : GraphCopy (spine t).Adj F.Adj) :
    F.Path t := by
  obtain ⟨f, inj, edges⟩ := h
  exact ⟨fun n => (f ((spine t).root n)).1,F.read_roots inj edges⟩

private theorem cast_step {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (a : Fin n) :
    Fin.cast h (a + 1) = Fin.cast h a + 1 := by
  subst m
  rfl

theorem graphCopy_of_path {t : Seq} (h : F.Path t) :
    GraphCopy (spine t).Adj F.Adj := by
  obtain ⟨g, hl, hb, hc⟩ := h
  have hlen (n : ℕ) : (spine t).len n = F.len (g n) := by
    unfold len
    rw [hl, hb]
    rfl
  let f : (spine t).Point → F.Point := fun x => ⟨g x.1, Fin.cast (hlen x.1) x.2⟩
  have hf : Function.Injective f := by
    rintro ⟨n, i⟩ ⟨m, j⟩ e
    have he : g n = g m := congrArg Sigma.fst e
    have hnm := congrArg F.level he
    rw [hl, hl] at hnm
    subst m
    have hij : i = j := Fin.cast_injective (hlen n) (eq_of_heq (Sigma.mk.inj e).2)
    rw [hij]
  have hstep (x) : f ((spine t).step x) = F.step (f x) := by
    obtain ⟨n,i⟩ := x
    change (⟨g n, Fin.cast (hlen n) (i + 1)⟩ : F.Point) = _
    rw [cast_step]
    rfl
  have hroot (n) : f ((spine t).root n) = F.root (g n) := by
    simp [root, f]
  have vertical (n m : ℕ) (e : (spine t).child n m) :
      F.Adj (f ((spine t).root n)) (f ((spine t).root m)) := by
    change m = n+1 at e
    subst m
    rw [hroot, hroot]
    exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl (hc n)⟩)
  refine ⟨f, hf, ?_⟩
  rintro x y (e | e | ⟨ex, ey, e⟩)
  · exact Or.inl ((hstep x).symm.trans (congrArg f e))
  · exact Or.inr (Or.inl ((hstep y).symm.trans (congrArg f e)))
  · rw [ex, ey]
    exact e.elim (vertical _ _) (fun h => F.symm (vertical _ _ h))

theorem copy_iff_path (t : Seq) : Copy (pattern t) (Hub.J F.Adj) ↔ F.Path t :=
  ⟨fun h => F.path_of_graphCopy (Hub.recover (spine t).irreflexive (spine_rich t)
    F.triangleFree h), fun h => Hub.liftCopy (F.graphCopy_of_path h)⟩

end Forest
end Continuum
