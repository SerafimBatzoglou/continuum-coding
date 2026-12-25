module

public import Continuum.Renumber
public import Continuum.OrdinalBound

/-! # Exact projections to numbered products -/

@[expose] public section
namespace Continuum
open Set
variable {D V C X F Y B : Type} {l : Set D → RealCode} {L : Set V → RealCode}

namespace Q
variable {e : D ↪ V}

theorem push_pull_restrict (l : Set D → RealCode) (e : D ↪ V) (p : Q L) :
    push L e (pull l e p) = p.restrict (range e) := by
  refine Q.ext ?_ rfl ?_
  · exact image_preimage_eq_inter_range
  · funext v n
    apply propext
    constructor
    · rintro ⟨x, rfl, h⟩
      exact ⟨h, mem_range_self x⟩
    · rintro ⟨h, x, rfl⟩
      exact ⟨x, rfl, h⟩

theorem Preserves.exact_lift (ok : Preserves l L e) (p : Q L) (q : Q l)
    (le : q ≤ pull l e p) : ∃ r ≤ p, pull l e r = q := by
  have sub := ok.push_mono le
  rw [push_pull_restrict] at sub
  obtain ⟨r, h, eq⟩ := lift_exact sub (image_subset_range _ _)
  rw [← push_pull_restrict l] at eq
  have h' := congrArg (pull l e) eq
  exact ⟨r, h, by simpa using h'⟩

end Q

namespace Cohen

theorem pull_mono (e : D ↪ V) : Monotone (pull (B := B) e) :=
  fun _ _ h x hx => h (e x) hx

theorem exact_lift (e : D ↪ V) (p : Cohen V B) (q : Cohen D B)
    (le : q ≤ pull e p) : ∃ r ≤ p, pull e r = q := by
  let r : Cohen V B := {
    val := Function.extend e q.val p.val
    fin := by
      refine (p.fin.union (q.fin.image e)).subset ?_
      intro v hv
      by_cases h : ∃ x, e x = v
      · obtain ⟨x,rfl⟩ := h
        exact Or.inr ⟨x, by simpa only [mem_ofPred_eq, e.injective.extend_apply] using hv, rfl⟩
      · exact Or.inl (by simpa only [mem_ofPred_eq, Function.extend_apply' _ _ _ h] using hv) }
  refine ⟨r, ?_, Cohen.ext (funext fun x => e.injective.extend_apply q.val p.val x)⟩
  intro v hv
  by_cases h : ∃ x, e x = v
  · obtain ⟨x, rfl⟩ := h
    exact (e.injective.extend_apply q.val p.val x).trans (le x hv)
  · exact Function.extend_apply' q.val p.val v h

end Cohen

namespace Level
variable {e : D ↪ V} (ok : Q.Preserves l L e) (a : C ↪ X) (b : F ↪ Y)

def pull (l : Set D → RealCode) (e : D ↪ V) (a : C ↪ X) (b : F ↪ Y)
    (p : Level L X Y) : Level l C F :=
  ((Q.pull l e p.1.1, Cohen.pull a p.1.2), Cohen.pull b p.2)

include ok in
theorem exact_lift (p : Level L X Y) (s : Level l C F)
    (le : s ≤ pull l e a b p) : ∃ q ≤ p, pull l e a b q = s := by
  obtain ⟨u, hu, eu⟩ := ok.exact_lift _ _ le.1.1
  obtain ⟨v, hv, ev⟩ := Cohen.exact_lift a _ _ le.1.2
  obtain ⟨w, hw, ew⟩ := Cohen.exact_lift b _ _ le.2
  exact ⟨((u,v),w), ⟨⟨hu,hv⟩,hw⟩, by simp [pull, eu, ev, ew]⟩

def projection (ok : Q.Preserves l L e) (a : C ↪ X) (b : F ↪ Y) :
    Projection (Level L X Y) (Level l C F) where
  proj := pull l e a b
  mono := fun _ _ h => ⟨⟨ok.pull_mono h.1.1, Cohen.pull_mono a h.1.2⟩, Cohen.pull_mono b h.2⟩
  lift := by
    intro p s le
    obtain ⟨q, h, eq⟩ := exact_lift ok a b p s le
    exact ⟨q, h, eq.le⟩

end Level

def Projection.id (P : Type) [Preorder P] : Projection P P where
  proj p := p
  mono := monotone_id
  lift := fun _ s le => ⟨s,le,le_rfl⟩

namespace Bits
variable {P S : Type} [Preorder P] [Preorder S]

/-- Replace the name by any definition with the same bit decisions. -/
def Enumeration.convert {x : Bits P} {y : Bits S} {p : P} {i : Mu}
    (enum : Enumeration x (Projection.id P) p i)
    (π : Projection P S) (eq : ∀ n q, x.bit n q ↔ y.bit n (π.proj q)) :
    Enumeration y π p i where
  value := enum.value
  stable := enum.stable
  total := enum.total
  inside u le a n h := (eq _ _).mp (enum.inside u le a n h)
  onto u le n h := enum.onto u le n ((eq _ _).mpr h)
  order u le a b n m h k := (eq _ _).symm.trans (enum.order u le a b n m h k)

end Bits

namespace Level
open Bits

/-- One bound for all occurrences of three fixed numbered names. The
enumeration witnessing a well-order may use all coordinates of the product. -/
theorem uniform_bound [Countable D] [Countable C] [Countable F]
    (x y z : Bits (Level l C F)) :
    ∃ δ : Mu, Labels.zero < δ ∧
      ∀ (e : D ↪ V) (ok : Q.Preserves l L e) (a : C ↪ X) (b : F ↪ Y)
        (p : Level L X Y) (i : Mu),
        let π := projection ok a b
        Enumeration (common (x.along π) (y.along π) (z.along π))
          (Projection.id _) p i → i < δ := by
  obtain ⟨δ, pos, bound⟩ := (common x y z).uniform_bound
  refine ⟨δ, pos, ?_⟩
  intro e ok a b p i π enum
  apply bound _ π p i
  exact enum.convert π (common_along x y z π (exact_lift ok a b))

end Level
end Continuum
