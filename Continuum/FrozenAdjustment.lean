import Continuum.LabelTransport

/-! # One list of labels for all separated triples with the same prefix data -/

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

variable {c : Layout I Vertices} {f : Fin 3 → I} {u : Prefixes c.Single}
    {t : Vertices → Mu} {z : Vertices → Mu → Mu}

def FreeAt (u : Prefixes c.Single) (f : Fin 3 → I) (z : Vertices → Mu → Mu) :=
  ∀ l : c.L, Free (Tags.G (u.tag (.inr l))) z
    (c.list (f 0) l) (c.list (f 1) l) (c.list (f 2) l)

structure Agreement (u : Prefixes c.Single) (f : Fin 3 → I)
    (t : Vertices → Mu) (z : Vertices → Mu → Mu) : Prop where
  tags : ∀ i x, t (c.single (f i) x) = u.tag x
  initial : ∀ i x j, z (c.single (f i) x) j.val = u.val x j
  free : FreeAt (c := c) u f z

theorem Agreement.align (h : Agreement (c := c) u f t z) (s : c.Separate f) :
    s.chart.Aligned t z u.δ := by
  constructor
  · intro i j x
    erw [s.single_eq,s.single_eq]
    exact (h.tags _ _).trans (h.tags _ _).symm
  · intro i j x ν l
    erw [s.single_eq,s.single_eq]
    exact (h.initial i x ⟨ν,l⟩).trans (h.initial j x ⟨ν,l⟩).symm
  · intro i x y n
    erw [s.single_eq]
    by_contra! bad
    exact n (u.diff (funext fun j =>
      (h.initial i x j).symm.trans ((bad j j.property).trans (h.initial i y j))))

theorem Agreement.numbered (h : Agreement (c := c) u f t z) (s : c.Separate f) :
    Labels.Numbered c.model.pos t z u.δ (tripleOf s) := by
  apply (h.align s).numbered (a := Embedding.refl _)
  intro l
  have e : t (s.chart.list ((Embedding.refl _) 0) l) = u.tag (.inr l) := h.tags 0 (.inr l)
  rw [e]
  exact h.free l

theorem Agreement.label (h : Agreement (c := c) u f t z) (s : c.Separate f)
    {g : Fin 3 → I} {r : Vertices → Mu} {w : Vertices → Mu → Mu}
    (a : Agreement (c := c) u g r w) (b : c.Separate g) {S : Set c.Triple}
    (inj : InjOn z (tripleOf s '' S)) (inj' : InjOn w (tripleOf b '' S))
    (hs : S.ncard = 3) :
    Labels.label t z (tripleOf s '' S) = Labels.label r w (tripleOf b '' S) := by
  apply preserve (h.numbered s) (a.numbered b) inj inj' _ _ hs
  · intro x
    obtain ⟨i,k⟩ := s.chart.represent (Embedding.refl _) x
    obtain ⟨j,l⟩ := b.chart.represent (Embedding.refl _) x
    unfold tripleOf
    erw [k,l,s.single_eq,b.single_eq]
    exact (h.tags i (c.model.pos x)).trans (a.tags j (c.model.pos x)).symm
  · intro x ν lt
    obtain ⟨i,k⟩ := s.chart.represent (Embedding.refl _) x
    obtain ⟨j,l⟩ := b.chart.represent (Embedding.refl _) x
    unfold tripleOf
    erw [k,l,s.single_eq,b.single_eq]
    exact (h.initial i (c.model.pos x) ⟨ν,lt⟩).trans (a.initial j (c.model.pos x) ⟨ν,lt⟩).symm

theorem freeze (c : Layout I Vertices) (u : Prefixes c.Single)
    (π : Projection P (A Data)) (C : Rows m P) :
    ∃ l : Set c.Triple → RealCode, ∀ (f : Fin 3 → I) (s : c.Separate f) (p : P),
      (∀ i, Pinned u π C (c.single (f i)) p) →
      (∀ z, (π.proj p).Matches (uncurry z) → FreeAt (c := c) u f z) →
      Frozen (codes π C) p l (tripleOf s) := by
  let l (S : Set c.Triple) : RealCode := {n | ∃ (f : Fin 3 → I) (s : c.Separate f), ∃ t z,
    Agreement (c := c) u f t z ∧ InjOn z (tripleOf s '' S) ∧
    n ∈ Labels.label t z (tripleOf s '' S)}
  refine ⟨l,?_⟩
  intro f s p g free q k S m
  let t := Function.extend (tripleOf s) (u.tag ∘ c.model.pos) (fun _ => Labels.zero)
  have same (i) (x : c.Single) : t (c.single (f i) x) = u.tag x := by
    have e : tripleOf s (c.model.place i x) = c.single (f i) x :=
      (s.chart.triple_place (Embedding.refl _) i x).trans (congrArg (fun b : c.Single ↪ Vertices => b x) (s.single_eq i))
    rw [← e]
    unfold t
    rw [(tripleOf s).injective.extend_apply]
    cases x <;> rfl
  have tags (v) (hv : v ∈ tripleOf s '' S) : (marked C v (t v)).atCond q := by
    obtain ⟨x,_,rfl⟩ := hv
    obtain ⟨i,e⟩ := s.chart.represent (Embedding.refl _) x
    unfold tripleOf
    erw [e,s.single_eq]
    erw [same i (c.model.pos x)]
    exact ((g i).down k).1 _
  have valid (z) (ok : (π.proj q).Matches (uncurry z)) : Agreement (c := c) u f t z :=
    ⟨same,fun i => ((g i).down k).2 z ok,free z (ok.weaken (π.mono k))⟩
  ext n
  refine Iff.trans ?_ (codes_at (π := π) tags n).symm
  constructor
  · rintro ⟨b,d,r,w,h,inj,hv⟩ v e
    refine ⟨v,le_rfl,?_⟩
    intro z i ok
    rwa [← h.label d (valid z (ok.weaken e)) s inj i m]
  · intro a
    obtain ⟨r,e,w⟩ := a _ le_rfl
    obtain ⟨z,inj,m⟩ := complete r ((Set.to_countable S).image (tripleOf s))
    exact ⟨f,s,t,z,valid z (m.weaken e),inj,w z inj m⟩

end Continuum.Preparation.Batch.Arrays
end
