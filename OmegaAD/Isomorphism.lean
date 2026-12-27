import OmegaAD.Twins

noncomputable section
namespace OmegaAD.Spec.Model
open Continuum Set OmegaAD.Tree
variable {T : Ground} {M N : Model T}

def Synchronized (h : Twins M N) (q : Cond T) := ∀ p ∈ M.pts,
  (q ≤ p ∧ q ≤ h.map p) ∨ (¬Compatible q p ∧ ¬Compatible q (h.map p))

theorem Synchronized.stronger {h : Twins M N} {q : Cond T} (a : Synchronized h q)
    {p : Cond T} (m : p ∈ M.pts) {s} (l : s ≤ q) :
    (s ≤ p ↔ s ≤ h.map p) ∧ (Compatible s p ↔ Compatible s (h.map p)) := by
  rcases a p m with ⟨x,y⟩ | ⟨x,y⟩
  · exact ⟨iff_of_true (l.trans x) (l.trans y),
      iff_of_true ⟨s,le_rfl,l.trans x⟩ ⟨s,le_rfl,l.trans y⟩⟩
  exact ⟨iff_of_false (fun k => x ⟨s,l,k⟩) (fun k => y ⟨s,l,k⟩),
    iff_of_false (fun ⟨r,k,b⟩ => x ⟨r,k.trans l,b⟩) (fun ⟨r,k,b⟩ => y ⟨r,k.trans l,b⟩)⟩

def PIC (T : Ground) : Prop :=
  ∀ (M N : Model T) (h : Twins M N), ∀ p ∈ M.pts,
    ∃ q ≤ p, q ≤ h.map p ∧ M.Master q ∧ N.Master q ∧ Synchronized h q

theorem isomorphism (T : Ground) : PIC T := by
  intro M N h p n
  obtain ⟨F⟩ := run h.paired n (E := ∅) countable_empty (by simp)
    (s := ∅) finite_empty (by simp [Room])
  obtain ⟨q,k⟩ := h.pair F
  have start := k 0
  rw [F.first] at start
  refine ⟨q,start.1,start.2,F.master (fun i => (k i).1),?_,?_⟩
  · intro D m
    obtain ⟨C,e,w⟩ := h.dense D m
    obtain ⟨i,u⟩ := F.meets C (Or.inl e)
    exact ⟨_,h.inside _ (F.inside i),w _ (F.inside i) u,(k i).2⟩
  · intro r m
    obtain ⟨i,w|w⟩ := F.meets _ (Or.inl (M.decide r m))
    · exact Or.inl ⟨(k i).1.trans w,(k i).2.trans (h.order _ (F.inside i) _ m w)⟩
    exact Or.inr ⟨fun ⟨z,l,d⟩ => w ⟨z,l.trans (k i).1,d⟩,
      fun ⟨z,l,d⟩ => h.incompat _ (F.inside i) _ m w ⟨z,l.trans (k i).2,d⟩⟩

end OmegaAD.Spec.Model
