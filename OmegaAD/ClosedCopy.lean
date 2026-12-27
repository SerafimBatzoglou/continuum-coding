import OmegaAD.Approximate

/-! Bounded topology on the forcing extension. Inverse continuity
is relative to the image and pointwise. The bound is allowed to vary. -/
noncomputable section
namespace OmegaAD.Space
open Continuum Value Set Cardinal Forcing
variable {P : Type} [Preorder P] {e : Table} {p : P} {C : Bits} {A : Name P}

theorem on_wire (e : Table) (C : Bits) : UniformMap (copy (P := P) e C) :=
  (push_continuous e).comp (wire_continuous C)

variable (s : CS.Sound P) (all : ∀ w, e.Covers w)
include s all

theorem inverse (h : LimitPoint e C A p) (a : I) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ b, ∀ v ≤ r, ∀ z, Near b A (copy e C z) v →
      Near a (back A) z v := by
  intro q l
  obtain ⟨d,hd⟩ := track_continuous (P := P) 1 a
  obtain ⟨r,k,b,g⟩ := capture s h d (fun j _ => all_rows s h all j) l
  refine ⟨r,k,b,?_⟩
  intro v t z m
  have eq := hd _ _ _ (g v t z m)
  rw [wire,extract] at eq
  simpa [back] using eq

theorem closed (h : LimitPoint e C A p) : (Equal A (copy e C (back A))).atCond p := by
  apply eq_at.mpr
  by_contra no
  obtain ⟨q,l,i,n⟩ := force_difference no
  obtain ⟨d,hd⟩ := on_wire (P := P) e C (inc i)
  obtain ⟨r,k,b,g⟩ := inverse s all h d q l
  obtain ⟨v,t,z,m⟩ := h r (k.trans l) (max b (inc i))
  have e' := hd _ _ _ (g v t z (fun j j' => m j (j'.trans_le (le_max_left ..))))
  exact n v (t.trans k) ((m i ((inc_higher _).trans_le (le_max_right ..)) v le_rfl).trans
    (e' i (inc_higher _) v le_rfl).symm)

omit s all in
theorem is_limit (e : Table) (C : Bits) (p : P) (z : Name P) :
    LimitPoint e C (copy e C z) p :=
  fun r _ _ => ⟨r,le_rfl,z,fun _ _ _ _ => Iff.rfl⟩

structure ClosedCopy (e : Table) (C : Bits) (P : Type) [Preorder P] [Nonempty P] : Prop where
  into : ∀ z, members false (copy e C (P := P) z) = ⊤
  forward : UniformMap (copy (P := P) e C)
  recovers : ∀ z : Name P, back (copy e C z) = z
  inverse : ∀ (z : Name P) (a : I) (p : P), ∃ r ≤ p, ∃ b,
    ∀ v ≤ r, ∀ w, Near b (copy e C z) (copy e C w) v → Near a z w v
  closed : ∀ (A : Name P) p, LimitPoint e C A p → (Equal A (copy e C (back A))).atCond p

theorem embedding [Nonempty P] (d : Designated e C P) : ClosedCopy e C P := by
  refine ⟨?_,on_wire e C,back_copy s all C,?_,fun _ _ => closed s all⟩
  · intro z
    apply member s all d
    change track 0 (wire C z) = _
    rw [wire,extract]
    rfl
  intro z a p
  have u := inverse s all (is_limit e C p z) a p le_rfl
  rw [back_copy s all] at u
  exact u

end OmegaAD.Space
