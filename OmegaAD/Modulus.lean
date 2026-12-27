import OmegaAD.EncodeNew

/-! Basic neighborhoods of arbitrary names. Agreement below a bound
is tested at every extension. Both the coding map and the track
maps have uniform forward moduli. -/
noncomputable section
namespace OmegaAD.Space
open Continuum Value Set Cardinal Forcing
variable {P : Type} [Preorder P] {a b : I} {p q : P} {e : Table} {z w : Name P}

def Near (a : I) (z w : Name P) (p : P) :=
  ∀ j < a, ∀ q ≤ p, (z j).atCond q ↔ (w j).atCond q

theorem Near.symm (h : Near a z w p) : Near a w z p := fun j l q k => (h j l q k).symm

theorem Near.down (h : Near a z w p) (l : q ≤ p) : Near a z w q :=
  fun j k r d => h j k r (d.trans l)

def UniformMap (F : Name P → Name P) :=
  ∀ a, ∃ b, ∀ z w p, Near b z w p → Near a (F z) (F w) p

theorem modulus {F : Name P → Name P} (g : I → I)
    (h : ∀ j z w p, Near (g j) z w p → (F z j).atCond p → (F w j).atCond p) :
    UniformMap F := by
  intro a
  obtain ⟨b,hb⟩ := smallBound (Index.small a) (fun j => g j.val)
  refine ⟨b,?_⟩
  intro z w p m j k q l
  have u : Near (g j) z w q := fun i c => (m.down l) i (c.trans (hb ⟨j,k⟩))
  exact ⟨h _ _ _ _ u,h _ _ _ _ u.symm⟩

theorem push_continuous (e : Table) : UniformMap (push (P := P) e) := by
  let g := Function.extend coords.mark (fun x => inc x.1) (fun _ => nat 0)
  apply modulus g
  intro j z w p m u
  by_cases t : j ∈ range coords.mark
  · obtain ⟨⟨a,i,t⟩,rfl⟩ := t
    rw [show g _ = inc a from coords.mark.injective.extend_apply _ _ (a,i,t)] at m
    obtain ⟨b,d,v⟩ := (at_mark ..).mp u
    exact (at_mark ..).mpr ⟨b,fun j k q l =>
      (m j (k.trans (inc_higher a)) q l).symm.trans (d j k q l),
      fun q l => (m a (inc_higher a) q l).symm.trans (v q l)⟩
  rw [off _ _ t] at u
  exact u.elim

def place : I × ℕ ↪ I where
  toFun x := ix x.1 (nat x.2)
  inj' := fun _ _ h => Prod.ext (ix_inj h).1 (nat.injective (ix_inj h).2)

def braid (f : ℕ → Name P) : Name P :=
  Function.extend place (fun x => f x.2 x.1) (fun _ => ⊥)

def track (n : ℕ) (z : Name P) : Name P := fun j => z (ix j (nat n))

theorem extract (f : ℕ → Name P) (n : ℕ) : track n (braid f) = f n :=
  funext fun i => place.injective.extend_apply (fun x => f x.2 x.1) (fun _ => ⊥) (i,n)

theorem track_continuous (n : ℕ) : UniformMap (track (P := P) n) :=
  modulus (fun j => inc (ix j (nat n))) (fun _ _ _ _ t =>
    (t _ (inc_higher _) _ le_rfl).mp)

def wire (C : Bits) (z : Name P) : Name P :=
  braid fun n => if n = 0 then check P C else if n = 1 then z else fun _ => ⊥

theorem wire_continuous (C : Bits) : UniformMap (wire (P := P) C) := by
  let g := Function.extend place (fun x => inc x.1) (fun _ => nat 0)
  apply modulus g
  intro j z w p m
  by_cases t : j ∈ range place
  · obtain ⟨⟨i,n⟩,rfl⟩ := t
    rw [show g _ = inc i from place.injective.extend_apply _ _ (i,n)] at m
    change (track n (wire C z) i).atCond p → (track n (wire C w) i).atCond p
    rw [wire,wire,extract,extract]
    split
    · exact id
    split
    · exact (m _ (inc_higher _) _ le_rfl).mp
    exact id
  classical
  have y (x : Name P) : wire C x j = ⊥ := by
    simp [wire,braid,Function.extend,show ¬∃ u, place u = j from t]
  rw [y,y]
  exact id

theorem UniformMap.comp {F G : Name P → Name P} (f : UniformMap F) (g : UniformMap G) :
    UniformMap (F ∘ G) := by
  intro a
  obtain ⟨b,h⟩ := f a
  obtain ⟨c,k⟩ := g b
  exact ⟨c,fun _ _ _ m => h _ _ _ (k _ _ _ m)⟩

end OmegaAD.Space
