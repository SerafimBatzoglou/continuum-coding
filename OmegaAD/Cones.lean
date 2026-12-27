import OmegaAD.Suslin

/-! Products of distinct tagged cones over one fixed forest. Merging does
not require the supports of the different factors to be disjoint. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Forcing Pattern Value Logic
variable {P : Type} [Preorder P] {T : I → Ground} {n : ℕ}

structure Roots (T : I → Ground) where
  X : Type
  small : Fintype X
  live : Nonempty X
  tree : X → I
  height : I
  root : X → ℕ
  legal : ∀ i, Label height (root i)
  distinct : Function.Injective fun i => (tree i,root i)

attribute [instance] Roots.small Roots.live

namespace Roots
variable (D : Roots T)
abbrev Tuple := D.X → ℕ
def support : S := Finset.univ.image D.tree
theorem mem (a : I) : a ∈ D.support ↔ ∃ x, D.tree x = a := by simp [support]
theorem nonempty : D.support.Nonempty :=
  ⟨_,(D.mem _).mpr ⟨Classical.arbitrary D.X,rfl⟩⟩

def nodes (a : I) (x : D.Tuple) :=
  ∀ i, (T (D.tree i)).below D.height (D.root i) a (x i)

def edge (a : I) (x : D.Tuple) (b : I) (y : D.Tuple) :=
  ∀ i, (T (D.tree i)).below a (x i) b (y i)

theorem above {a : I} {x : D.Tuple} (h : D.nodes a x) : D.height < a :=
  ((T _).typed (h (Classical.arbitrary D.X))).1

theorem extend {a : I} (l : D.height < a) : ∃ x, D.nodes a x := by
  choose f hf using fun i => (T (D.tree i)).extend l (D.legal i)
  exact ⟨f,hf⟩

def Finds (P : Type) [Preorder P] (pol : Bool) : Prop :=
  ∀ p : P, ∀ A : I → D.Tuple → P → Prop, Persistent A →
    (∀ a x q, A a x q → D.nodes a x) → High A p →
      ∃ r ≤ p, ∃ a b, a < b ∧ ∃ x y, A a x r ∧ A b y r ∧ (D.edge a x b y ↔ pol = true)

end Roots

def Protected (e : Table) (T : I → Ground) (P : Type) [Preorder P] : Prop :=
  ∀ D : Roots T, source e D.support → ∀ pol, D.Finds P pol

theorem fresh {X : Type} [Fintype X] (i : X → I) {a : I} (f : X → ℕ)
    (h : ∀ x, Label a (f x)) :
    ∃ g : X → ℕ, Function.Injective g ∧ ∀ x, (T (i x)).below a (f x) (inc a) (g x) := by
  classical
  let R (s : Finset X) := ∃ g : X → ℕ, Set.InjOn g s ∧
    ∀ x ∈ s, (T (i x)).below a (f x) (inc a) (g x)
  have choose_s (s : Finset X) : R s := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp,by simp⟩
    | @insert x s _ ih =>
      obtain ⟨g,u,k⟩ := ih
      obtain ⟨y,w,d⟩ := (T (i x)).split (h x) (s.sup g)
      have ne (z) (hz : z ∈ s) : g z ≠ y := ((Finset.le_sup hz : g z ≤ s.sup g).trans_lt w).ne
      refine ⟨Function.update g x y,?_,?_⟩
      · intro b hb c hc eq
        by_cases e : b = x
        · subst b
          by_cases j : c = x
          · exact j.symm
          rw [Function.update_self,Function.update_of_ne j] at eq
          exact (ne c ((Finset.mem_insert.mp hc).resolve_left j) eq.symm).elim
        · by_cases j : c = x
          · subst c
            rw [Function.update_self,Function.update_of_ne e] at eq
            exact (ne b ((Finset.mem_insert.mp hb).resolve_left e) eq).elim
          rw [Function.update_of_ne e,Function.update_of_ne j] at eq
          exact u ((Finset.mem_insert.mp hb).resolve_left e)
            ((Finset.mem_insert.mp hc).resolve_left j) eq
      · intro b hb
        by_cases j : b = x
        · rw [j,Function.update_self]
          exact d
        rw [Function.update_of_ne j]
        exact k b ((Finset.mem_insert.mp hb).resolve_left j)
  obtain ⟨g,u,k⟩ := choose_s Finset.univ
  exact ⟨g,fun _ _ e => u (Finset.mem_univ _) (Finset.mem_univ _) e,
    fun x => k x (Finset.mem_univ _)⟩

namespace Bundle
variable (D : Fin n → Roots T)
abbrev X := Σ j, (D j).X
def index (z : X D) := (D z.1).tree z.2
def part (x : X D → ℕ) (j : Fin n) : (D j).Tuple := fun i => x ⟨j,i⟩
def support : S := Finset.univ.biUnion fun j => (D j).support

theorem merge :
    ∃ a, ∃ f : X D → ℕ, Function.Injective f ∧ ∀ j, (D j).nodes a (part D f j) := by
  obtain ⟨b,h⟩ := smallBound (X := Fin n) (by
    exact Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one)
    (fun j => (D j).height)
  choose g hg using fun j => (D j).extend (h j)
  obtain ⟨f,u,k⟩ := fresh (T := T) (index D) (a := b) (fun z => g z.1 z.2)
    (fun z => ((T _).typed (hg z.1 z.2)).2.2)
  exact ⟨inc b,f,u,fun j x => (T ((D j).tree x)).trans (hg j x) (k ⟨j,x⟩)⟩

end Bundle
end OmegaAD.Tree
