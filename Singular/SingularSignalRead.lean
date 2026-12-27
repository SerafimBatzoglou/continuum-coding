import SingularSignalEdge
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

open BooleanTest (lit)
variable {L : (Fin 4 → I) → ℕ → Value P}

open Board
variable {σ : Projection R (Board L)} {f : Path R} {x : I}

def Identifies (σ : Projection R (Board L)) (r : R) (f : Path R) (x : I) :=
  ∀ s ≤ r, ∀ a u, (f a u).atCond s ↔ (names L x a u).atCond (σ.proj s)

def From (σ : Projection R (Board L)) (r : R) (f : Fin 4 → Path R) (k : ℕ)
    (j : Bool) (b : H₁) :=
  ∀ s ≤ r, ∀ a ≥ b, ∀ u : Fin 4 → ℕ, (∀ i, (f i a (u i)).atCond s) →
    (lit (mark L a u k) j).atCond (σ.proj s)

def Eventually (σ : Projection R (Board L)) (r : R) (f : Fin 4 → Path R) (k : ℕ)
    (j : Bool) :=
  ∀ s ≤ r, ∃ t ≤ s, ∃ b, From σ t f k j b

theorem identifiedUnique (c : SingularProduct.Through ℵ₀ P)
    (h : Identifies σ r f x) {y : I} (g : Identifies σ r f y) : x = y := by
  by_contra ne
  obtain ⟨q,l,a,u,v,e,b,d⟩ := separate c (σ.proj r) ne
  obtain ⟨t,k,m⟩ := σ.lift r q l
  have z := (g t k a u).mp ((h t k a u).mpr (Value.down _ m b))
  exact e (Board.unique z (Value.down _ m d))

theorem reading (c : SingularProduct.Through ℵ₀ P)
    {f : Fin 4 → Path R} {v : Fin 4 → I}
    (h : ∀ i, Identifies σ r (f i) (v i)) (k : ℕ) (j : Bool) :
    Eventually σ r f k j ↔ (lit (L v k) j).atCond (σ.proj r).base := by
  constructor
  · intro e
    apply Value.regular
    intro p b
    obtain ⟨q,l,d⟩ := (head L).lift _ p b
    obtain ⟨s,w,y⟩ := σ.lift r q l
    obtain ⟨t,o,i,z⟩ := e s w
    obtain ⟨m,n,a,g⟩ := Board.eventually c (σ.proj t) v
    let u := max i a
    obtain ⟨r',l',e',d'⟩ := enter c m (range v) (countable_range _) u
    obtain ⟨t',j',k'⟩ := σ.lift t r' (l'.trans n)
    have s' := j'.trans (o.trans w)
    let xs (i : Fin 4) := r'.node (v i) u
    have occ (i : Fin 4) : (names L (v i) u (xs i)).atCond (σ.proj t') :=
      Value.down _ k' (here (e' (mem_range_self i)) d')
    have r'' := z t' j' u (le_max_left _ _) xs (fun i => (h i _ s' _ _).mpr (occ i))
    exact ⟨(σ.proj t').base,(Ext.first ((σ.mono (j'.trans o)).trans y)).trans d,
      (g _ (k'.trans l') u (le_max_right _ _) xs occ k j).mp r''⟩
  intro e s l
  obtain ⟨q,m,b,g⟩ := Board.eventually c (σ.proj s) v
  obtain ⟨t,d,o⟩ := σ.lift s q m
  refine ⟨t,d,b,?_⟩
  intro w y a k' u h'
  have v' := (y.trans d).trans l
  exact (g _ ((σ.mono y).trans o) a k' u
    (fun i => (h i _ v' _ _).mp (h' i)) k j).mpr (Value.down _ (Ext.first (σ.mono v')) e)
end Singular.Signal
end
