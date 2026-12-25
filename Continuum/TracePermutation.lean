import Continuum.CopyTraces

/-! # Read the isomorphism from the images of the attached cycles -/

noncomputable section
namespace Continuum.BooleanTest.Universal
open Value Language Source Presentation Presented

variable {P X : Type} [Preorder P] {p q r : P} {t : ℕ → Value P}
    {D : Triples X} {f : ℕ → X → Value P} {u : Seq}

namespace Trace
variable (w : Trace q t f)

def map (v : V w.real) := w.images (serial w.real v)

theorem value (n : ℕ) (x : V w.real) (l : serial w.real x ≤ n) :
    (f (serial w.real x) (w.map x)).atCond (w.stage n) := w.point n _ l ⟨x,rfl⟩

theorem injective (h : Embeds p t D f) (l : q ≤ p) : Function.Injective w.map := by
  intro x y e
  let n := max (serial w.real x) (serial w.real y)
  apply Source.injective w.real
  exact (h.inj _ _ _ _ _ ((w.below n).trans l)
    (w.value n x (le_max_left _ _)) (w.value n y (le_max_right _ _))).mpr e

theorem maps (h : Embeds p t D f) (l : q ≤ p) (x y z : V w.real)
    (e : pattern w.real x y z) : D (w.map x) (w.map y) (w.map z) := by
  let a := serial w.real x
  let b := serial w.real y
  let c := serial w.real z
  let n := a + b + c + depth a + depth b + depth c
  have d : (edge t a b c).atCond (w.stage n) := by
    apply pick (⟨w.real,x,y,z,rfl,rfl,rfl,e⟩ :
      {v // Block.Edge (serial v) (pattern v) a b c})
    apply (all_at ..).mpr
    rintro ⟨j,hj⟩
    apply w.bits
    change j ≤ n
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    unfold n
    omega
  exact h.maps a b c _ _ _ _ ((w.below n).trans l) d
    (w.value n x (show a ≤ n by unfold n; omega))
    (w.value n y (show b ≤ n by unfold n; omega))
    (w.value n z (show c ≤ n by unfold n; omega))

end Trace

/-- A vertex carrying a cycle stores the finite attempt at its base.
The other two cases cannot occur as images of cycle roots. -/
def read (i : ℕ) : Vertex u → ℕ
  | .node v => (v.1.data i).2.1
  | _ => 0

variable {g : ℕ → Vertex u → Value P}

theorem Trace.permutation (w : Trace q t g) (h : Embeds p t (K u) g) (l : q ≤ p) :
    ∃ e : Equiv.Perm ℕ,
      (∀ i, e i = read i (w.images (label i 0))) ∧
      ∀ i j, w.real (Cantor.pair i j) = u (Cantor.pair (e i) (e j)) := by
  obtain ⟨m,eq,inj,edge⟩ := Hub.recover_map (spine w.real).irreflexive (spine_rich w.real)
    (forest u).triangleFree (w.injective h l) (w.maps h l)
  obtain ⟨lev,bits,ch⟩ := (forest u).read_roots inj edge
  obtain ⟨e,f,a⟩ := path_permutation (fun n => (m ((spine w.real).root n)).1) lev bits ch
  refine ⟨e,fun i => ?_,a⟩
  change e i = read i (w.map (.node ((spine w.real).root i)))
  rw [eq]
  exact f i

theorem Trace.root (w : Trace q t g) (i : ℕ) :
    (g (label i 0) (w.images (label i 0))).atCond (w.stage (label i 0)) :=
  w.point _ _ le_rfl ⟨.node ((spine w.real).root i),rfl⟩

end Continuum.BooleanTest.Universal
end
