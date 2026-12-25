module

public import Continuum.Template

/-!
# The equivalence and the plateau in §2, Proposition on the bound

Satisfaction below is literal evaluation of the closed Π₂ syntax.
The bounded graph matrix is arbitrary.
-/

@[expose] public section
namespace Continuum.FiniteHeight.Template
open Language Cardinal

variable {m : ℕ} (F : Matrix (Params m))

abbrev G (b x d : V m) := ∃ w, Graph F mem (trueAt m) b x d w

structure Exact : Prop where
  total : ∀ b, Checks.Ord mem b → ∃ x d, G F b x d
  onto : ∀ x, Checks.Subset mem x (top m) → ∃ b d, G F b x d
  single : ∀ b x d y e, G F b x d → G F b y e → x = y ∧ d = e
  bit : ∀ b x d, G F b x d → (UnitBit mem d ↔ Stationary mem (top m) x)

theorem unpack (h : (sentence F).holds (mem (m := m))) (q : Ask → V m) :
    ∃ p, Conditions F mem (trueAt m) q p := by
  obtain ⟨l,hl,ne⟩ := valid (m := m)
  obtain ⟨p,hp⟩ := h (Sum.elim (trueAt m) (Sum.elim l q))
  exact ⟨p,((sentence_eval _ _ _ _ _ _).mp hp hl).resolve_left (ne _)⟩

theorem exact_of_holds (h : (sentence F).holds (mem (m := m))) :
    base (m+1) ≤ 2 ^ ℵ₀ ∧ Exact F := by
  let z := top m
  constructor
  · rw [← zero_card m,← fresh_iff]
    intro Y
    obtain ⟨p,hp⟩ := unpack F h (ask Y z z z z z z z z)
    exact ⟨_,hp.1⟩
  constructor
  · intro b hb
    obtain ⟨p,hp⟩ := unpack F h (ask z b z z z z z z z)
    exact ⟨_,_,_,hp.2.1 hb⟩
  · intro x hx
    obtain ⟨p,hp⟩ := unpack F h (ask z z x z z z z z z)
    exact ⟨_,_,_,hp.2.2.1 hx⟩
  · rintro b x d y e ⟨w,g⟩ ⟨u,k⟩
    obtain ⟨p,hp⟩ := unpack F h (ask z b x d w y e u z)
    exact hp.2.2.2.1 ⟨g,k⟩
  · rintro b x d ⟨w,g⟩
    constructor
    · intro one c club
      obtain ⟨p,hp⟩ := unpack F h (ask z b x d w z z z c)
      exact hp.2.2.2.2.1 ⟨g,one,club⟩
    · intro stat
      rcases g.2.2.1 with zero | one
      · obtain ⟨p,hp⟩ := unpack F h (ask z b x d w z z z z)
        obtain ⟨club,miss⟩ := hp.2.2.2.2.2 ⟨g,zero⟩
        exact (miss (stat _ club)).elim
      · exact one

theorem pack (fresh : base (m+1) ≤ 2 ^ ℵ₀) (g : Exact F) (q : Ask → V m) :
    ∃ p, Conditions F mem (trueAt m) q p := by
  let z := top m
  let R := Graph F mem (trueAt m)
  have lower := (fresh_iff (zeroHeight m)).mpr (by rw [zero_card]; exact fresh)
  obtain ⟨y,hy⟩ := lower (q .collection)
  have total : ∃ x d w, Checks.Ord mem (q .index) → R (q .index) x d w := by
    by_cases h : Checks.Ord mem (q .index)
    · obtain ⟨x,d,w,e⟩ := g.total _ h
      exact ⟨x,d,w,fun _ => e⟩
    · exact ⟨z,z,z,fun k => (h k).elim⟩
  have onto : ∃ b e u, Checks.Subset mem (q .x) (top m) → R b (q .x) e u := by
    by_cases h : Checks.Subset mem (q .x) (top m)
    · obtain ⟨b,e,u,r⟩ := g.onto _ h
      exact ⟨b,e,u,fun _ => r⟩
    · exact ⟨z,z,z,fun k => (h k).elim⟩
  have neg : ∃ c, R (q .index) (q .x) (q .d) (q .w) ∧ Empty mem (q .d) →
      Club mem c (top m) ∧ ¬ Meets mem (q .x) c := by
    by_cases h : R (q .index) (q .x) (q .d) (q .w) ∧ Empty mem (q .d)
    · have notStat : ¬ Stationary mem (top m) (q .x) :=
        fun hs => ((g.bit _ _ _ ⟨_,h.1⟩).mpr hs).1 h.2
      unfold Stationary at notStat
      obtain ⟨c,hc⟩ := not_forall.mp notStat
      exact ⟨c,fun _ => not_imp.mp hc⟩
    · exact ⟨z,fun k => (h k).elim⟩
  obtain ⟨x,d,w,ht⟩ := total
  obtain ⟨b,e,u,ho⟩ := onto
  obtain ⟨c,hc⟩ := neg
  refine ⟨reply z y x d w b e u c,hy,ht,ho,?_,?_,hc⟩
  · exact fun ⟨a,b⟩ => g.single _ _ _ _ _ ⟨_,a⟩ ⟨_,b⟩
  · exact fun ⟨a,one,club⟩ => (g.bit _ _ _ ⟨_,a⟩).mp one _ club

theorem holds_of_exact (fresh : base (m+1) ≤ 2 ^ ℵ₀) (g : Exact F) :
    (sentence F).holds (mem (m := m)) := by
  intro u
  let a := fun i => u (.inl i)
  let l := fun j => u (.inr (.inl j))
  let q := fun t => u (.inr (.inr t))
  have e : u = Sum.elim a (Sum.elim l q) := by
    funext j
    rcases j with i | (j|t) <;> rfl
  rw [e]
  let z := top m
  by_cases ok : Lists mem a l
  · by_cases esc : ∃ f, Escape mem a f
    · obtain ⟨f,hf⟩ := esc
      exact ⟨fun _ => f,(sentence_eval ..).mpr fun _ => .inl hf⟩
    · have eq := identify ok (not_exists.mp esc)
      obtain ⟨p,hp⟩ := pack F fresh g q
      exact ⟨p,(sentence_eval ..).mpr fun _ => .inr (eq.symm ▸ hp)⟩
  · exact ⟨fun _ => z,(sentence_eval ..).mpr fun h => (ok h).elim⟩

theorem bound : (sentence F).holds (mem (m := m)) ↔ base (m+1) ≤ 2 ^ ℵ₀ ∧ Exact F :=
  ⟨exact_of_holds F,fun h => holds_of_exact F h.1 h.2⟩

theorem full_plateau (h : (sentence F).holds (mem (m := m))) (i : ℕ) (hi : i < m+1) :
    2 ^ base i = base (m+1) := by
  obtain ⟨lower,g⟩ := (bound F).mp h
  apply plateau _ _ i hi
  · rw [fresh_iff,zero_card]
    exact lower
  · apply via_graph (fun b x => ∃ d, G F b x d)
    · intro x hx
      obtain ⟨b,d,w,e⟩ := g.onto x hx
      exact ⟨b,e.1,d,w,e⟩
    · rintro b x y ⟨d,e⟩ ⟨d',e'⟩
      exact (g.single b x d y d' e e').1

end Continuum.FiniteHeight.Template
