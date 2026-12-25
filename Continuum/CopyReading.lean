import Continuum.TracePermutation

/-! # Every new embedding gives a Boolean permutation reading the real -/

noncomputable section
namespace Continuum.BooleanTest.Universal
open Value Language Source Presentation Presented

variable {P X : Type} [Preorder P] {p q r : P} {t : ℕ → Value P}
    {D : Triples X} {f : ℕ → X → Value P} {u : Seq}

variable {g : ℕ → Vertex u → Value P}

def graph (g : ℕ → Vertex u → Value P) (i j : ℕ) : Value P :=
  ⨆ x : {x // read i x = j}, g (label i 0) x.val

variable (h : Embeds p t (K u) g)
include h

theorem Embeds.cover (i : ℕ) : (⨆ j, graph g i j).atCond p := by
  apply (some_at ..).mpr
  intro q l
  obtain ⟨w⟩ := h.trace .c l
  exact ⟨_,w.below (label i 0),read i (w.images (label i 0)),pick ⟨_,rfl⟩ (w.root i)⟩

theorem Embeds.onto (j : ℕ) : (⨆ i, graph g i j).atCond p := by
  apply (some_at ..).mpr
  intro q l
  obtain ⟨w⟩ := h.trace .c l
  obtain ⟨e,eq,_⟩ := w.permutation h l
  let i := e.symm j
  have v : read i (w.images (label i 0)) = j := (eq _).symm.trans (e.apply_symm_apply _)
  exact ⟨_,w.below (label i 0),i,pick ⟨_,v⟩ (w.root i)⟩

theorem Embeds.pair_read {i j a b : ℕ} (l : q ≤ p)
    (x : (graph g i a).atCond q) (y : (graph g j b).atCond q) :
    ∃ r ≤ q, (i = j ↔ a = b) ∧
      (lit (t (Cantor.pair i j)) (u (Cantor.pair a b))).atCond r := by
  obtain ⟨v,k,c,m⟩ := (some_at ..).mp x q le_rfl
  obtain ⟨s,d,z,n⟩ := (some_at ..).mp y v k
  have sp := d.trans (k.trans l)
  obtain ⟨w⟩ := h.trace .c sp
  obtain ⟨e,eq,bits⟩ := w.permutation h sp
  have read_eq (r : ℕ) (b : Vertex u) (a : (g (label r 0) b).atCond s) :
      e r = read r b := by
    rw [eq]
    exact congrArg _ ((h.inj _ _ _ _ _ ((w.below _).trans sp) (w.root r)
      (Value.down _ (w.below _) a)).mp rfl)
  have ea := (read_eq i c.val (Value.down _ d m)).trans c.property
  have eb := (read_eq j z.val n).trans z.property
  refine ⟨_,(w.below (Cantor.pair i j)).trans (d.trans k),?_,?_⟩
  · rw [← ea,← eb,e.injective.eq_iff]
  · rw [← ea,← eb,← bits]
    exact w.bits _ _ le_rfl

theorem Embeds.reads : ∃ F : PermutationAt p, Reads F u t := by
  have bij : ∀ q ≤ p, ∀ i j k l, (graph g i j).atCond q → (graph g k l).atCond q →
      (i = k ↔ j = l) := by
    intro q v i j k l a b
    obtain ⟨_,_,e,_⟩ := h.pair_read v a b
    exact e
  refine ⟨⟨graph g,h.cover,h.onto,bij⟩,?_⟩
  intro q l i j a b x y
  apply Value.regular
  intro s d
  obtain ⟨r,v,_,e⟩ := h.pair_read (d.trans l) (Value.down (graph g i a) d x)
    (Value.down (graph g j b) d y)
  exact ⟨r,v,e⟩

end Continuum.BooleanTest.Universal
end
