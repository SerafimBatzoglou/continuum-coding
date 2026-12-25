import Continuum.FixedPrefixes

/-! # Transfer of labels between separated triples with common prefixes -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {P R V I J X Y : Type} [Preorder P] [Preorder R]
    {s : I → Set V} {idx : I → Kappa} {a : I → P} {root : Set V} {p : P}

open Function

open Iteration.Prescribe (Raw)
variable {K : Type}

open Iteration.Prescribe SmallName BooleanTest Test
open Iteration.Prescribe.Whole

open FiniteHeight.Tower.Eval
variable {D : Type} {C : Cells 1 P} {π : Projection P ArrayOrder}

namespace Layout
open Layouts (tripleOf)
variable {c : Layout I Addresses} {f : Fin 3 → I} {u : Prefixes c.Single}
    {t : Addresses → Mu} {z : Addresses → Mu → Mu}

def FreeAt (u : Prefixes c.Single) (f : Fin 3 → I) (z : Addresses → Mu → Mu) :=
  ∀ l : c.L, Free (Tags.G (u.tag (.inr l))) z
    (c.list (f 0) l) (c.list (f 1) l) (c.list (f 2) l)

structure Agreement (u : Prefixes c.Single) (f : Fin 3 → I)
    (t : Addresses → Mu) (z : Addresses → Mu → Mu) : Prop where
  inj : Injective z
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
    {g : Fin 3 → I} {r : Addresses → Mu} {w : Addresses → Mu → Mu}
    (a : Agreement (c := c) u g r w) (b : c.Separate g) {S : Set c.Triple}
    (hs : S.ncard = 3) :
    Labels.label t z (tripleOf s '' S) = Labels.label r w (tripleOf b '' S) := by
  apply (h.numbered s).preserve (a.numbered b) h.inj a.inj _ _ hs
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



theorem labels (c : Layout I Addresses) (u : Prefixes c.Single) :
    ∃ l : Set c.Triple → RealCode, ∀ (f : Fin 3 → I) (s : c.Separate f) t z,
      Agreement (c := c) u f t z → Q.Preserves l (Labels.label t z) (tripleOf s) := by
  by_cases ex : ∃ f, c.Separate f ∧ ∃ t z, Agreement (c := c) u f t z
  · obtain ⟨f,s,t,z,h⟩ := ex
    exact ⟨fun S => Labels.label t z (tripleOf s '' S),fun _ b _ _ a _ m => h.label s a b m⟩
  exact ⟨fun _ => ∅,fun _ s _ _ a => (ex ⟨_,s,_,_,a⟩).elim⟩

theorem freeze (c : Layout I Addresses) (u : Prefixes c.Single)
    (π : Projection P ArrayOrder) (C : Cells 1 P) :
    ∃ l : Set c.Triple → RealCode, ∀ (f : Fin 3 → I) (s : c.Separate f) (p : P),
      (∀ i, u.Fixed π C (c.single (f i)) p) →
      (∀ z, (π.proj p).Matches (uncurry z) → FreeAt (c := c) u f z) →
      Frozen (keyLabels π C) p l (tripleOf s) := by
  obtain ⟨l,h⟩ := c.labels u
  refine ⟨l,?_⟩
  intro f s p g free q k S m
  let t := Function.extend (tripleOf s) (u.tag ∘ c.model.pos) (fun _ => Labels.zero)
  have same (i) (x : c.Single) : t (c.single (f i) x) = u.tag x := by
    have e : tripleOf s (c.model.place i x) = c.single (f i) x :=
      (s.chart.triple_place (Embedding.refl _) i x).trans (congrArg (fun b : c.Single ↪ Addresses => b x) (s.single_eq i))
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
  have eq (z) (inj : Injective z) (ok : (π.proj q).Matches (uncurry z)) :
      l S = Labels.label t z (tripleOf s '' S) :=
    h f s t z ⟨inj,same,fun i => ((g i).down k).2 z ok,free z (ok.weaken (π.mono k))⟩ S m
  ext n
  refine Iff.trans ?_ (keyLabels_at (π := π) tags n).symm
  constructor
  · intro a
    apply seen
    intro z i ok
    rwa [← eq _ i ok]
  · intro a
    obtain ⟨r,e,w⟩ := a _ le_rfl
    obtain ⟨z,inj,m⟩ := completeRows vertex_size r
    rw [eq _ inj (m.weaken e)]
    exact w z inj m

end Layout
end Continuum.Preparation
end
