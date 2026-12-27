import SingularOpSyntax
/-! Compositional proofs of definability in the actual bounded grammar.
A world assigns values to the variables. Extending an assignment is
represented by a pair of the old world and the new bound variable. -/
namespace Singular.Syntax
open Continuum.Language Matrix Godel

abbrev Env (W : Type 1) (α : Type) := W → α → Z
variable {W : Type 1} {α : Type} {v : Env W α}

def Term (v : Env W α) (x : W → Z) := ∃ i, ∀ w, v w i = x w
def Built (v : Env W α) (P : W → Prop) := ∃ F : Matrix α, ∀ w, F.eval belongs (v w) ↔ P w

def more (v : Env W α) : Env (W × Z) (Option α) := fun w => add (v w.1) w.2
def base (α : Type) : Env (α → Z) α := id

variable {x y t : W → Z} {P Q : W → Prop} {R : W → Z → Prop}

theorem first (i : α) : Term (base α) (fun w => w i) := ⟨i,fun _ => rfl⟩
theorem last (v : Env W α) : Term (more v) Prod.snd := ⟨none,fun _ => rfl⟩
theorem weaken {z : W × Z → Z} (eq : ∀ w, z (w.1,∅) = z w)
    (h : Term v (fun w => z (w,∅))) : Term (more v) z := by
  obtain ⟨a,e⟩ := h
  exact ⟨some a,fun w => (e w.1).trans (eq w)⟩

theorem relMem (a : Term v x) (b : Term v y) : Built v (fun w => x w ∈ y w) := by
  obtain ⟨i,g⟩ := a
  obtain ⟨j,h⟩ := b
  exact ⟨.mem i j,fun w => by rw [eval_mem,g,h]⟩
theorem relEq (a : Term v x) (b : Term v y) : Built v (fun w => x w = y w) := by
  obtain ⟨i,g⟩ := a
  obtain ⟨j,h⟩ := b
  exact ⟨.eq i j,fun w => by rw [eval_eq,g,h]⟩
theorem relLink (a : Term v x) (b : Term v y) (c : Term v t) :
    Built v (fun w => pr (x w) (y w) ∈ t w) := by
  obtain ⟨i,g⟩ := a
  obtain ⟨j,h⟩ := b
  obtain ⟨k,l⟩ := c
  exact ⟨Matrix.link k i j,fun w => by rw [eval_link,g,h,l,link_iff]⟩

theorem both (a : Built v P) (b : Built v Q) : Built v (fun w => P w ∧ Q w) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  exact ⟨.and f g,fun w => by rw [eval_and,h,k]⟩
theorem either (a : Built v P) (b : Built v Q) : Built v (fun w => P w ∨ Q w) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  exact ⟨f.or g,fun w => by rw [eval_or,h,k]⟩
theorem implies (a : Built v P) (b : Built v Q) : Built v (fun w => P w → Q w) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  exact ⟨f.imp g,fun w => by rw [eval_imp,h,k]⟩
theorem no (a : Built v P) : Built v (fun w => ¬P w) := by
  obtain ⟨f,h⟩ := a
  exact ⟨.neg f,fun w => by rw [eval_neg,h]⟩
theorem every (a : Term v x) (b : Built (more v) (fun w => R w.1 w.2)) :
    Built v (fun w => ∀ u ∈ x w, R w u) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨f,k⟩ := b
  refine ⟨.all i f,fun w => ?_⟩
  rw [eval_all,h]
  exact forall_congr' fun u => imp_congr_right fun _ => k (w,u)
theorem one (a : Term v x) (b : Built (more v) (fun w => R w.1 w.2)) :
    Built v (fun w => ∃ u ∈ x w, R w u) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨f,k⟩ := b
  refine ⟨Matrix.ex i f,fun w => ?_⟩
  rw [eval_ex,h]
  exact exists_congr fun u => and_congr Iff.rfl (k (w,u))

theorem relIff (a : Built v P) (b : Built v Q) : Built v (fun w => P w ↔ Q w) := by
  obtain ⟨f,h⟩ := both (implies a b) (implies b a)
  exact ⟨f,fun w => (h w).trans ⟨fun t => ⟨t.1,t.2⟩,fun t => ⟨t.mp,t.mpr⟩⟩⟩

theorem relPair (a : Term v x) (b : Term v y) (c : Term v t) :
    Built v (fun w => t w = pr (x w) (y w)) := by
  obtain ⟨i,g⟩ := a
  obtain ⟨j,h⟩ := b
  obtain ⟨k,l⟩ := c
  exact ⟨Matrix.pair k i j,fun w => by rw [eval_pair,g,h,l,pair_iff]⟩

theorem relOrd (a : Term v x) : Built v (fun w => (x w).IsOrdinal) := by
  obtain ⟨i,g⟩ := a
  refine ⟨Matrix.ordinal i,fun w => ?_⟩
  simp only [eval_ordinal,g,ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  exact ⟨fun h => ⟨fun u m _ n => h.1 u m _ n,fun u m z k _ l => h.2 u m z k _ l⟩,
    fun h => ⟨fun u m _ n => h.1 u m n,fun u m z k _ l => h.2 u m z k l⟩⟩

theorem relSub (a : Term v x) (b : Term v y) : Built v (fun w => x w ⊆ y w) := by
  obtain ⟨i,g⟩ := a
  obtain ⟨j,h⟩ := b
  refine ⟨Matrix.subset i j,fun w => ?_⟩
  rw [eval_subset,g,h]
  exact ⟨fun h _ m => h _ m,fun h _ m => h m⟩

theorem liftToMatrix {P : (α → Z) → Prop} (b : Built (base α) P) :
    ∃ F : Matrix α, ∀ v, F.eval belongs v ↔ P v := b

macro "matrixStep" : tactic =>
  `(tactic| first
    | apply every | apply one | apply both | apply either | apply no | apply implies | apply relIff
    | apply relLink | apply relPair | apply relMem | apply relEq | apply relOrd | apply relSub
    | apply last | (apply weaken; exact fun _ => rfl) | apply first | assumption)

macro "buildMatrix" : tactic => `(tactic| repeat' matrixStep)

end Singular.Syntax
