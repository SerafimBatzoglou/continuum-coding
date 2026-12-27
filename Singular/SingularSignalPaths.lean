import SingularSignalBound
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

abbrev Matrix (I P : Type) [Preorder P] := I → H₁ → ℕ → Value P
abbrev Path (R : Type) [Preorder R] := H₁ → ℕ → Value R

def Coherent (M : Matrix I P) :=
  ∀ (i j : I) (a b : H₁), a ≤ b → ∀ p u v w,
    (M i a u).atCond p → (M j a v).atCond p →
    (M i b w).atCond p → (M j b w).atCond p → u = v

def Through (π : Projection R P) (M : Matrix I P) (f : Path R) (r : R) :=
  (∀ a, ∀ s ≤ r, ∃ t ≤ s, ∃ u, (f a u).atCond t) ∧
  ∀ a b, a ≤ b → ∀ s ≤ r, ∀ u v, (f a u).atCond s → (f b v).atCond s →
    ∃ t ≤ s, ∃ x, (M x a u).atCond (π.proj t) ∧ (M x b v).atCond (π.proj t)

def Different (π : Projection R P) (M : Matrix I P) (f : Path R) (x : I)
    (a : H₁) (r : R) :=
  ∃ u v, u ≠ v ∧ (f a u).atCond r ∧ (M x a v).atCond (π.proj r)

def Agrees (π : Projection R P) (M : Matrix I P) (f : Path R) (r : R) (x : I) :=
  ∀ t ≤ r, ∀ a, ¬Different π M f x a t

structure Fusion (M : Matrix I P) where
  support : P → Set I
  count : ∀ p, #(support p) ≤ ℵ₀
  height : P → H₁
  raise : ∀ p a, ∃ q ≤ p, a < height q
  capture : ∀ g : ℕ → P, Antitone g → StrictMono (height ∘ g) →
    ∃ p : P, (∀ n, p ≤ g n) ∧ ∃ a : H₁, (∀ n, height (g n) < a) ∧
      ∀ q ≤ p, ∀ x u, (M x a u).atCond q →
        ∃ t ≤ q, ∃ n, ∃ y ∈ support (g n), (M y a u).atCond t

variable {M : Matrix I P} {f : Path R}

theorem matchNode (h : Through π M f r) {s : R} (l : s ≤ r) (a : H₁) :
    ∃ t ≤ s, ∃ u x, (f a u).atCond t ∧ (M x a u).atCond (π.proj t) := by
  obtain ⟨v,d,u,b⟩ := h.1 a s l
  obtain ⟨t,k,x,c,_⟩ := h.2 a a le_rfl v (d.trans l) u u b b
  exact ⟨t,k.trans d,u,x,Value.down _ k b,c⟩

theorem below (h : Through π M f r) (c : Coherent M)
    {s t : R} {a b : H₁} {w : ℕ} {x : I} (l : t ≤ s) (k : s ≤ r) (e : a ≤ b)
    (u : (f b w).atCond s) (v : (M x b w).atCond (π.proj s)) :
    ¬Different π M f x a t := by
  rintro ⟨i,j,ne,g,d⟩
  obtain ⟨z,m,y,w',a'⟩ := h.2 a b e t (l.trans k) i w g (Value.down _ l u)
  exact ne (c y x a b e _ i j w w' (Value.down _ (π.mono m) d) a'
    (Value.down _ (π.mono (m.trans l)) v))

end Singular.Signal
end
