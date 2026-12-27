import OmegaAD.Graft

/-! Above a prescribed cut use all lifts, with no cofinal branch
selection. Thus every coherent bounded fragment can serve as an
ordinary promise for the purpose of a bounded extension. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Set OmegaAD.Tree OmegaAD.Spec
variable {T : Ground} {a b d : I}

def back (T : Ground) (a b : I) := Word.map (T.anc a b)
def inflate (T : Ground) (d b : I) (H : Req ℕ) : Req ℕ := back T d b ⁻¹' H

theorem positive_word (h : nat 0 < a) (w : Word ℕ) : w.Legal a :=
  fun _ => Segment.label h _

theorem lift_word (T : Ground) (h : nat 0 < a) (l : a < b) :
    Function.Surjective (back T a b) := by
  intro w
  choose f hf using fun x => T.extend l (Segment.label h x)
  exact ⟨Word.map f w,by
    rw [back,Word.map_comp,show T.anc a b ∘ f = id from funext fun x => T.anc_of (hf x)]
    rfl⟩

theorem inflate_high (T : Ground) (h : nat 0 < d) (k : d ≤ a) (l : a < b) (H : Req ℕ) :
    back T a b '' inflate T d b H = inflate T d a H := by
  have e (w : Word ℕ) : back T d a (back T a b w) = back T d b w :=
    Word.project k l.le (positive_word ((h.trans_le k).trans l) w)
  exact Subset.antisymm
    (by rintro _ ⟨w,m,rfl⟩; exact show back T d a (back T a b w) ∈ H from (e w).symm ▸ m)
    (by
      intro w m
      obtain ⟨v,rfl⟩ := lift_word T (h.trans_le k) l w
      exact ⟨v,show back T d b v ∈ H from e v ▸ (show back T d a (back T a b v) ∈ H from m),rfl⟩)

theorem inflate_low (T : Ground) (h : nat 0 < d) (k : a ≤ d) (l : d < b) (H : Req ℕ) :
    back T a b '' inflate T d b H = back T a d '' H := by
  have e : back T a b = back T a d ∘ back T d b :=
    funext fun w => (Word.project k l.le (positive_word (h.trans l) w)).symm
  rw [e,image_comp,inflate,image_preimage_eq _ (lift_word T h l)]

structure Fragment (T : Ground) (d : I) where
  start : I
  le : start ≤ d
  dim : ℕ
  pos : 0 < dim
  family : I → Set (Req ℕ)
  blank : ∀ a < start, family a = ∅
  small : ∀ a ≤ d, (family a).Countable
  live : ∀ a ≥ start, a ≤ d → (family a).Nonempty
  disperses : ∀ a ≤ d, ∀ H ∈ family a, Dispersed H
  shape : ∀ a ≤ d, ∀ H ∈ family a, ∀ w ∈ H,
    w.n = dim ∧ w.Legal a ∧ Function.Injective w.node
  coherent : ∀ a b, start ≤ a → a ≤ b → b ≤ d →
    (fun H => back T a b '' H) '' family b = family a

namespace Fragment
variable (F : Fragment T d)

def fill (a : I) : Set (Req ℕ) :=
  if a ≤ d then F.family a else inflate T d a '' F.family d

theorem early (m : a ≤ d) : F.fill a = F.family a := ite_eq_left m
theorem late (m : d < a) : F.fill a = inflate T d a '' F.family d := ite_eq_right (not_le.mpr m)

theorem projects (h : nat 0 < d) (g : F.start ≤ a) (l : a ≤ b) :
    (fun H => back T a b '' H) '' F.fill b = F.fill a := by
  rcases le_or_gt b d with m|m
  · rw [F.early m,F.early (l.trans m)]
    exact F.coherent a b g l m
  rw [F.late m,image_image]
  rcases le_or_gt a d with k|k
  · rw [F.early k,← F.coherent a d g k le_rfl]
    exact congrArg (fun f => f '' F.family d) (funext (inflate_low T h k m))
  rw [F.late k]
  rcases l.eq_or_lt with rfl|l
  · have self : back T a a = id := by
      funext w
      rw [back,show T.anc a a = id from funext (T.anc_self _)]
      rfl
    simp [self]
  exact congrArg (fun f => f '' F.family d) (funext (inflate_high T h k.le l))

end Fragment
end OmegaAD.CS
