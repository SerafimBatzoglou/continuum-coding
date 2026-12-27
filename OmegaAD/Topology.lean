import OmegaAD.Fibers

/-! Boolean values for closed range and continuity in the bounded
topology. Input neighborhoods, output neighborhoods, and their bounds
are independently quantified. -/
noncomputable section
namespace OmegaAD.Space
open Continuum Value Forcing
variable {P : Type} [Preorder P] {p : P} {e : Table} {C : Bits} {z w : Name P} {a : I}

def ball (a : I) (z w : Name P) :=
  ⨅ i : Set.Iio a, bi (z i.val) (w i.val)

theorem ball_at : (ball a z w).atCond p ↔ Near a z w p := by
  simp only [ball,all_at,bi_at]
  exact ⟨fun t i l => t ⟨i,l⟩,fun h i => h i.val i.property⟩

def ContinuousAt (f : Name P → Name P) (z : Name P) :=
  ⨅ a, ⨆ b, ⨅ w, (ball b z w)ᶜ ⊔ ball a (f z) (f w)

def InverseAt (f : Name P → Name P) (z : Name P) :=
  ⨅ a, ⨆ b, ⨅ w, (ball b (f z) (f w))ᶜ ⊔ ball a z w

def closedRange (f : Name P → Name P) :=
  ⨅ A, (⨅ b, ⨆ z, ball b A (f z))ᶜ ⊔ (⨆ z, Equal A (f z))

def EmbeddingValue (f : Name P → Name P) :=
  (⨅ z, ContinuousAt f z) ⊓ ((⨅ z, InverseAt f z) ⊓ closedRange f)

theorem UniformMap.locality {f : Name P → Name P} (h : UniformMap f) :
    ∀ z w, Equal z w ≤ Equal (f z) (f w) := by
  intro z w p u
  refine eq_at.mpr fun q l i => ?_
  obtain ⟨b,k⟩ := h (inc i)
  exact k z w p (fun j _ r t => eq_at.mp u r t j) i (inc_higher _) q l

theorem UniformMap.value {f : Name P → Name P} (h : UniformMap f) :
    (⨅ z, ContinuousAt f z) = ⊤ := by
  apply top_unique
  intro p _
  simp only [ContinuousAt,all_at,some_at,imp_at,ball_at]
  intro z a q _
  obtain ⟨b,k⟩ := h a
  exact ⟨q,le_rfl,b,fun w r _ => k z w r⟩

variable [Nonempty P] (h : ClosedCopy e C P)
include h

theorem injective (z w : Name P) :
    Equal (copy e C z) (copy e C w) = Equal z w := by
  apply le_antisymm _ (h.forward.locality _ _)
  have k := Projection.BV.local_decode 1 (copy e C z) (copy e C w)
  change _ ≤ Equal (back _) (back _) at k
  rwa [h.recovers,h.recovers] at k

theorem inverse_value :
    (⨅ z, InverseAt (copy (P := P) e C) z) = ⊤ := by
  apply top_unique
  intro p _
  simp only [InverseAt,all_at,some_at,imp_at,ball_at]
  intro z a q _
  obtain ⟨r,k,b,m⟩ := h.inverse z a q
  exact ⟨r,k,b,fun w v t => m v t w⟩

theorem range_closed : closedRange (copy (P := P) e C) = ⊤ := by
  apply top_unique
  intro p _
  simp only [closedRange,all_at,imp_at,some_at,ball_at]
  intro A q _ m r l
  exact ⟨r,le_rfl,back A,Value.down _ l (h.closed A q (fun s k b => m b s k))⟩

theorem embedding_value : EmbeddingValue (copy (P := P) e C) = ⊤ :=
  inf_eq_top_iff.mpr ⟨h.forward.value,inf_eq_top_iff.mpr ⟨inverse_value h,range_closed h⟩⟩

end OmegaAD.Space
