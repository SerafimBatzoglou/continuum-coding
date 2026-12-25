module

public import Continuum.Projection

/-! # Relabeling countably supported names -/

@[expose] public section
namespace Continuum
open Set
variable {D V H C X F Y B : Type}
  {l : Set D → RealCode} {L : Set V → RealCode} {k : Set H → RealCode}

theorem Q.push_push (k : Set H → RealCode) (L : Set V → RealCode)
    (e : D ↪ V) (g : V ↪ H) (p : Q l) :
    push k g (push L e p) = push k (e.trans g) p := by
  refine Q.ext (image_image _ _ _) rfl ?_
  funext v n
  apply propext
  constructor
  · rintro ⟨_, rfl, x, rfl, bit⟩
    exact ⟨x, rfl, bit⟩
  · rintro ⟨x, rfl, bit⟩
    exact ⟨_, rfl, x, rfl, bit⟩

namespace Cohen

theorem push_off (e : D ↪ V) (p : Cohen D B) {v : V} (hv : v ∉ range e) :
    (push e p).val v = none := Function.extend_apply' p.val (fun _ => none) v hv

theorem push_push (e : D ↪ V) (g : V ↪ H) (p : Cohen D B) :
    push g (push e p) = push (e.trans g) p := by
  apply Cohen.ext
  funext w
  by_cases hg : w ∈ range g
  · obtain ⟨v,rfl⟩ := hg
    rw [push_val]
    by_cases he : v ∈ range e
    · obtain ⟨x,rfl⟩ := he
      exact (push_val _ _ _).trans (push_val (e.trans g) p x).symm
    · rw [push_off e p he, push_off (e.trans g) p]
      rintro ⟨x,h⟩
      exact he ⟨x,g.injective h⟩
  · rw [push_off _ _ hg, push_off (e.trans g) p]
    rintro ⟨x,h⟩
    exact hg ⟨e x,h⟩

theorem pull_push (e : D ↪ V) (p : Cohen D B) : pull e (push e p) = p :=
  Cohen.ext (funext (push_val _ _))

theorem le_push_pull (e : D ↪ V) (p : Cohen V B) : p ≤ push e (pull e p) := by
  intro v hv
  obtain ⟨x,rfl⟩ := push_subset e _ hv
  exact (push_val e (pull e p) x).symm

theorem push_pull (e : D ↪ V) (p : Cohen V B) (h : p.supp ⊆ range e) :
    push e (pull e p) = p := by
  refine le_antisymm ?_ (le_push_pull e p)
  intro v hv
  obtain ⟨x,rfl⟩ := h hv
  exact push_val _ _ _

end Cohen

namespace Level

noncomputable def push (L : Set V → RealCode) (e : D ↪ V) (a : C ↪ X) (b : F ↪ Y)
    (p : Level l C F) : Level L X Y :=
  ((Q.push L e p.1.1, Cohen.push a p.1.2), Cohen.push b p.2)

variable (e : D ↪ V) (a : C ↪ X) (b : F ↪ Y)

theorem pull_push (L : Set V → RealCode) (p : Level l C F) :
    pull l e a b (push L e a b p) = p := by
  simp [pull, push, Cohen.pull_push]

theorem push_pull (l : Set D → RealCode) (p : Level L X Y)
    (h : p.1.1.supp ⊆ range e) (u : p.1.2.supp ⊆ range a) (v : p.2.supp ⊆ range b) :
    push L e a b (pull l e a b p) = p := by
  simp [pull, push, Q.push_pull l _ _ h, Cohen.push_pull _ _ u, Cohen.push_pull _ _ v]

theorem push_push {U T : Type} (L : Set V → RealCode) (k : Set H → RealCode)
    (g : V ↪ H) (a' : X ↪ U) (b' : Y ↪ T) (p : Level l C F) :
    push k g a' b' (push L e a b p) =
      push k (e.trans g) (a.trans a') (b.trans b') p := by
  simp only [push, Q.push_push, Cohen.push_push]

theorem le_push_iff (ok : Q.Preserves l L e) (p : Level L X Y) (u : Level l C F) :
    p ≤ push L e a b u ↔ pull l e a b p ≤ u := by
  constructor
  · intro le
    have m : pull l e a b p ≤ pull l e a b (push L e a b u) :=
      (projection ok a b).mono le
    rwa [pull_push] at m
  · intro le
    have h : p ≤ push L e a b (pull l e a b p) := by
      refine ⟨⟨?_, Cohen.le_push_pull _ _⟩, Cohen.le_push_pull _ _⟩
      change p.1.1 ≤ Q.push L e (Q.pull l e p.1.1)
      rw [Q.push_pull_restrict]
      exact Q.le_restrict _ _
    exact h.trans ⟨⟨ok.push_mono le.1.1, Cohen.push_mono a le.1.2⟩, Cohen.push_mono b le.2⟩

end Level

/-- Positive antichain entries, represented as pairs of a bit and a condition.
The arguments also work for overlapping entries. -/
abbrev Recipe (P : Type) := Set (ℕ × P)

namespace Recipe
variable {P S T : Type}

def move (f : P → S) (u : Recipe P) : Recipe S := Prod.map id f '' u

theorem move_move (g : S → T) (f : P → S) (u : Recipe P) :
    move g (move f u) = move (g ∘ f) u := by
  unfold move
  rw [image_image]
  rfl

theorem move_undo (f : P → S) (g : S → P) (u : Recipe P)
    (h : ∀ n p, (n,p) ∈ u → g (f p) = p) : move g (move f u) = u := by
  rw [move_move]
  ext ⟨n,p⟩
  constructor
  · rintro ⟨⟨m,q⟩, hm, eq⟩
    have eq' : (m, g (f q)) = (n,p) := eq
    rw [h m q hm] at eq'
    exact eq' ▸ hm
  · intro hp
    exact ⟨⟨n,p⟩, hp, Prod.ext rfl (h n p hp)⟩

variable [Preorder P] [Preorder S]

def read (u : Recipe P) : Bits P where
  bit n p := ∀ q ≤ p, ∃ r ≤ q, ∃ a, (n,a) ∈ u ∧ r ≤ a
  stable _ _ _ le h q sub := h q (sub.trans le)

/-- A supported recipe can be read on the exact projection to its positions. -/
theorem read_move (π : Projection P S) (g : S → P)
    (lift : ∀ p s, s ≤ π.proj p → ∃ u ≤ p, π.proj u = s)
    (adj : ∀ p s, p ≤ g s ↔ π.proj p ≤ s)
    (u : Recipe S) (m : ℕ) (p : P) :
    (read (move g u)).bit m p ↔ (read u).bit m (π.proj p) := by
  constructor
  · intro h s le
    obtain ⟨q,hq,eq⟩ := lift _ _ le
    obtain ⟨v,hv,_,⟨⟨k,a⟩,ha,eq'⟩,sub⟩ := h q hq
    change (k,g a) = (_,_) at eq'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
    exact ⟨_, (π.mono hv).trans_eq eq, a, ha, (adj _ _).mp sub⟩
  · intro h q le
    obtain ⟨s,hs,a,ha,sub⟩ := h _ (π.mono le)
    obtain ⟨v,hv,eq⟩ := lift _ _ hs
    exact ⟨v, hv, g a, ⟨(m,a),ha,rfl⟩, (adj _ _).mpr (eq.trans_le sub)⟩

theorem level_read (e : D ↪ V) (ok : Q.Preserves l L e) (a : C ↪ X) (b : F ↪ Y)
    (u : Recipe (Level l C F)) :
    read (move (Level.push L e a b) u) = (read u).along (Level.projection ok a b) := by
  have bit := read_move (Level.projection ok a b) (Level.push L e a b)
    (Level.exact_lift ok a b) (Level.le_push_iff e a b ok) u
  have ext {x y : Bits (Level L X Y)} (h : ∀ n p, x.bit n p ↔ y.bit n p) : x = y := by
    cases x
    cases y
    congr
    funext n p
    exact propext (h n p)
  exact ext bit

end Recipe
end Continuum
