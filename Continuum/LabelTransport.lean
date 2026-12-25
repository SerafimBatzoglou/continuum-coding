import Continuum.PinnedRows

/-! # Transporting numbered labels using injectivity only on the queried triple -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe SmallName Test
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ} {L : LabelsAt P V}

open Exclusion

open Function Sealing
variable {s : I → Set V} {idx : I → Domain} {a : I → P} {root : Set V}

variable {D : Type} {C : Rows m P} {π : Projection P (A Data)}

open Layouts (tripleOf)
open Iteration.Prescribe.Whole

theorem image_label (f : D → V) (t : V → Mu) (z : V → Mu → Mu) (s : Set D) :
    Labels.label t z (f '' s) = Labels.label (t ∘ f) (z ∘ f) s := by
  have eq : Labels.charged t z (f '' s) ↔ Labels.charged (t ∘ f) (z ∘ f) s := by
    have e (i : Mu) (u v w : D) : Free (Tags.G i) z (f u) (f v) (f w) ↔
        Free (Tags.G i) (z ∘ f) u v w := Iff.rfl
    simp [Labels.charged,e]
  have sp : {ν | Labels.splits z (f '' s) ν} = {ν | Labels.splits (z ∘ f) s ν} := by
    ext
    simp [Labels.splits]
  classical
  let choose (p : Prop) (S : Set Mu) := if h : p ∧ S.Nonempty then
    Labels.real (wellFounded_lt.min S h.2) else Labels.real Labels.zero
  exact congrArg₂ choose (propext eq) sp

theorem preserve {pos : D → I} {t r : V → Mu} {z w : V → Mu → Mu} {f g : D ↪ V}
    {δ : Mu} {s : Set D} (hf : Labels.Numbered pos t z δ f)
    (hg : Labels.Numbered pos r w δ g) (inj : InjOn z (f '' s)) (inj' : InjOn w (g '' s))
    (tags : ∀ x, t (f x) = r (g x)) (aligned : ∀ x ν, ν < δ → z (f x) ν = w (g x) ν)
    (hs : s.ncard = 3) : Labels.label t z (f '' s) = Labels.label r w (g '' s) := by
  let a : s ↪ V := (Embedding.subtype _).trans f
  let b : s ↪ V := (Embedding.subtype _).trans g
  have n {t : V → Mu} {z : V → Mu → Mu} {f : D ↪ V} (h : Labels.Numbered pos t z δ f) :
      Labels.Numbered (fun i : s => pos i.val) (fun i => t (f i.val)) (fun i => z (f i.val))
        δ (Embedding.refl _) :=
    ⟨fun _ _ => h.separate _ _,fun _ _ _ d => h.same _ _ _
      ⟨fun e => d.1 (Subtype.ext e),fun e => d.2.1 (Subtype.ext e),fun e => d.2.2 (Subtype.ext e)⟩⟩
  have eq (e : D ↪ V) : e '' s = (fun i : s => e i.val) '' univ := by
    ext
    simp
  have size : (univ : Set s).ncard = 3 := by simpa using hs
  rw [eq f,eq g,image_label,image_label]
  have h := (n hf).preserve (n hg)
    (fun x y h => a.injective (inj (mem_image_of_mem _ x.property) (mem_image_of_mem _ y.property) h))
    (fun x y h => b.injective (inj' (mem_image_of_mem _ x.property) (mem_image_of_mem _ y.property) h))
    (fun x => tags x.val) (fun x => aligned x.val) size
  simpa only [Embedding.refl_apply,image_id',Function.comp_def] using! h

end Continuum.Preparation.Batch.Arrays
end
