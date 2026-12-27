import OmegaAD.Guide

/-! Arbitrary distinct cofinal branches below the cut. Completeness
tests may use branches without a top node in the original tree. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum OmegaAD.Tree Set
variable {T : Ground} {δ : I} {X : Type}

structure Bundle (T : Ground) (δ : I) (X : Type) where
  limit : δ ∈ limits
  proj : I → X → ℕ
  legal : ∀ a < δ, ∀ x, Label a (proj a x)
  follows : ∀ a b, a ≤ b → b < δ → ∀ x, T.anc a b (proj b x) = proj a x
  diff : ∀ x y, x ≠ y → ∃ a < δ, proj a x ≠ proj a y

def actual (T : Ground) {δ} (l : δ ∈ limits) : Bundle T δ ℕ where
  limit := l
  proj a := T.anc a δ
  legal _ h _ := T.legal h.le (fun e => (l.1.ne e.symm).elim)
  follows _ _ h k _ := T.anc_comp h k.le (fun e => (l.1.ne e.symm).elim)
  diff _ _ := T.separate l

namespace Bundle
variable (B : Bundle T δ X)

def cost (p : Cond T) (x : X) := p.pay p.ht (B.proj p.ht x)
def project (a : I) (s : Caps X) : Caps ℕ := (fun t => (B.proj a t.1,t.2)) '' s

theorem value {p : Cond T} {a} (k : p.ht ≤ a) (l : a < δ) (x : X) :
    p.value a (B.proj a x) = B.cost p x := by
  rw [Cond.value,B.follows _ _ k l,cost]

theorem rises {p q : Cond T} (e : q ≤ p) (l : q.ht < δ) (x : X) :
    B.cost p x ≤ B.cost q x := by
  rw [← B.value e.ht l,← B.value (p := q) le_rfl l]
  exact Cond.value_mono e le_rfl (B.legal _ l x)

theorem room {p : Cond T} {a} (k : p.ht ≤ a) (l : a < δ) {s : Caps X} :
    Room (p.value a) (B.project a s) ↔ Room (B.cost p) s := by
  constructor
  · intro h t m
    rw [← B.value k l]
    exact h _ (mem_image_of_mem _ m)
  · rintro h _ ⟨t,m,rfl⟩
    exact (B.value k l _).trans_lt (h t m)

theorem split {w : Word X} (j : Function.Injective w.node) (b : I) (l : b < δ) :
    ∃ a < δ, b ≤ a ∧ Function.Injective (B.proj a ∘ w.node) := by
  classical
  have step (s : Finset (Fin w.n × Fin w.n)) :
      ∃ a < δ, b ≤ a ∧ ∀ t ∈ s, B.proj a (w.node t.1) = B.proj a (w.node t.2) → t.1 = t.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨b,l,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a,h,u,y⟩ := ih
      by_cases ne : i.1 = i.2
      · refine ⟨a,h,u,?_⟩
        intro t m
        rcases Finset.mem_insert.mp m with rfl|v
        · exact fun _ => ne
        · exact y _ v
      obtain ⟨c,k,v⟩ := B.diff _ _ (j.ne ne)
      have e := max_lt h k
      refine ⟨_,e,u.trans (le_max_left ..),?_⟩
      intro t m f
      have back (d) (p : d ≤ max a c) : B.proj d (w.node t.1) = B.proj d (w.node t.2) := by
        rw [← B.follows d _ p e,f,B.follows d _ p e]
      rcases Finset.mem_insert.mp m with rfl|m
      · exact (v (back _ (le_max_right ..))).elim
      · exact y _ m (back _ (le_max_left ..))
  obtain ⟨a,h,u,g⟩ := step Finset.univ
  exact ⟨a,h,u,fun i k => g (i,k) (Finset.mem_univ _)⟩

end Bundle

theorem cap_word [Nonempty X] {g : X → ℚ} {s : Caps X} (k : Legal g s) :
    ∃ w : Word X, 0 < w.n ∧ Function.Injective w.node ∧ w.Above g ∧
      ∀ f, w.Above f → Room f s := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t,l,h,⟨a,m,_⟩⟩ := k.node x
  let _ := h.finite.fintype
  let _ : Nonempty t := ⟨⟨a,m⟩⟩
  let e := (Fintype.equivFin t).symm
  refine ⟨⟨Fintype.card t,fun i => (e i).val.1,fun i => (e i).val.2⟩,Fintype.card_pos,?_,
    fun i => h.room _ (e i).property,?_⟩
  · intro i j d
    change (e i).val.1 = (e j).val.1 at d
    apply e.injective
    exact Subtype.ext (Prod.ext d (h.unique _ _ _ (e i).property
      (by rw [d]; exact (e j).property)))
  · intro f b z u
    obtain ⟨i,y⟩ := e.surjective ⟨z,l u⟩
    have v : f (e i).val.1 < (e i).val.2 := b i
    rwa [y] at v

end OmegaAD.Spec
