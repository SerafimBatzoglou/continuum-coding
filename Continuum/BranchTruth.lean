import Continuum.PathDescent

/-! # Preserving exact branch decisions and the tree axioms through projection -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {R : Type} [Preorder R] {τ : Cardinal.{0}} {G : Ranked R P ρ}
    {a c d : R} {u : Set I}

variable {π : Projection R P} {μ β : Cardinal.{0}} {B : Levels P β μ}
  {X : Path R μ} {u v : Index β} {o t h₀ : Index μ}

variable {S : Set (Index β)} {z : Index μ × Index μ}

def Exact (B : Levels P β μ) (v : Value P) :=
  ∀ p, (∃ x, CofinalPath B p x) ↔ v.atCond p

theorem Exact.iff_branch {v : Value P} (E : Node β μ ↪ Index μ) :
    Exact B v ↔ ∀ p, Nonempty (Branch (bits E B) p) ↔ v.atCond p := by
  constructor
  · intro e p
    rw [← e]
    exact ⟨fun ⟨b⟩ => ⟨b.path,b.cofinal⟩,fun ⟨_,m⟩ => ⟨m.branch E⟩⟩
  intro e p
  rw [← e]
  exact ⟨fun ⟨_,m⟩ => ⟨m.branch E⟩,fun ⟨b⟩ => ⟨b.path,b.cofinal⟩⟩

theorem Exact.move {v : Value P} (t : Exact B v) (s : Pools P θ τ ρ)
    (cc : π.QuotientCC ρ) (reg : RegularHeight μ) (lt : ρ < μ)
    (cp : ClosurePoints μ P) (low : ClosurePoints ρ P) :
    Exact (moveTree π B) (pull π v) := by
  intro a
  constructor
  · rintro ⟨X,m⟩
    change v.atCond (π.proj a)
    apply Value.regular
    intro p l
    obtain ⟨c,k,h⟩ := π.lift _ _ l
    have n : CofinalPath (moveTree π B) c X := fun i => (m i).down k
    obtain ⟨q,d,e⟩ := n.descend s cc reg lt cp low
    exact ⟨q,d.trans h,(t q).mp e⟩
  intro h
  obtain ⟨y,m⟩ := (t _).mpr h
  exact ⟨project π y,fun i => through_iff.mpr (m i)⟩

theorem Proper.move {C : Node β μ ↪ Index μ} (π : Projection R P)
    (g : Proper (bits C B) (π.proj a)) : Proper (bits C (moveTree π B)) a := by
  refine ⟨fun _ _ _ _ => node_bits,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    simp only [bits_project,← pull_join]
    exact g.onto j
  · intro c l i j x
    rw [bits_project,bits_project]
    exact g.disjoint _ (π.mono l) i j x
  · intro c l x y m d k
    rw [bits_project] at m
    obtain ⟨q,e,i,j,t,u,v⟩ := g.typed _ (π.mono l) x y m _ (π.mono k)
    obtain ⟨z,f,o⟩ := π.lift _ _ e
    refine ⟨z,f,i,j,?_,?_,v⟩ <;> rw [bits_project]
    · exact Value.down (bits C B 2 x i) o t
    exact Value.down (bits C B 2 y j) o u
  · intro c l x y z
    simp only [bits_project]
    exact g.trans _ (π.mono l) x y z
  · intro c l i j y t m
    rw [bits_project] at m
    apply (some_at ..).mpr
    intro d k
    obtain ⟨q,e,x,v,w⟩ := (some_at ..).mp (g.previous _ (π.mono l) i j y t m) _ (π.mono k)
    obtain ⟨z,f,o⟩ := π.lift _ _ e
    refine ⟨z,f,x,?_,?_⟩ <;> rw [bits_project]
    · exact Value.down (bits C B 2 x i) o v
    exact Value.down (bits C B 1 x y) o w
  · intro c l i x y z
    simp only [bits_project]
    exact g.unique _ (π.mono l) i x y z
  intro c l x y z m n
  rw [bits_project] at m n
  rcases g.linear _ (π.mono l) x y z m n with e|e
  · exact Or.inl e
  right
  rw [bits_project,bits_project]
  intro d k
  obtain ⟨q,h,w⟩ := e _ (π.mono k)
  obtain ⟨r,f,o⟩ := π.lift _ _ h
  exact ⟨r,f,w.imp (Value.down (bits C B 1 x y) o) (Value.down (bits C B 1 y x) o)⟩

end Continuum.Preparation.Batch.Grove
end
