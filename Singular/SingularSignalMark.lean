import SingularSignalSize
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

namespace Board
variable {p q r : Board L} {x y : I} {a b : H₁}

def mark (L : Data I P) (a : H₁) (u : Fin 4 → ℕ) (k : ℕ) : Value (Board L) :=
  close fun p => a ∈ p.d ∧ p.bits a u k = true

theorem present (l : a ∈ p.d) (u : Fin 4 → ℕ) (k : ℕ) :
    (lit (mark L a u k) (p.bits a u k)).atCond p := by
  cases e : p.bits a u k with
  | false =>
    intro q b v
    obtain ⟨r,g,_,d⟩ := v q le_rfl
    rw [Ext.same (g.trans b) a l,e] at d
    contradiction
  | true =>
    intro q b
    exact ⟨q,le_rfl,Ext.longer b l,by rw [Ext.same b a l,e]⟩

theorem levelRead (cl : SingularProduct.Through ℵ₀ P) (h : q ≤ p)
    (v : Fin 4 → I) (e : ∀ i, v i ∈ p.s) (g : p.ceiling ≤ a)
    (u : Fin 4 → ℕ) (n : ∀ i, (names L (v i) a (u i)).atCond q)
    (k : ℕ) (j : Bool) :
    (lit (mark L a u k) j).atCond q ↔ (lit (L v k) j).atCond q.base := by
  have joint (t : Board L) (b : t ≤ q) :
      ∃ r ≤ t, ∃ i, (lit (mark L a u k) i).atCond r ∧ (lit (L v k) i).atCond r.base := by
    obtain ⟨r,l,_,d,_⟩ := extend cl t a
    have z := l.trans b
    have w : (fun i => r.node (v i) a) = u :=
      funext fun i => read (Ext.more (z.trans h) (e i)) d (Value.down _ z (n i))
    have c := Ext.commit (z.trans h) a d (fun t => (belowCeiling t).not_ge g) v e k
    unfold atRow at c
    rw [w] at c
    exact ⟨r,l,_,present d u k,c⟩
  constructor
  · intro r
    apply Value.regular
    intro b l
    obtain ⟨t,g,d⟩ := (head L).lift q b l
    obtain ⟨z,m,i,f,o⟩ := joint t g
    have ij := BooleanTest.lit_unique f (Value.down _ (m.trans g) r)
    exact ⟨z.base,(Ext.first m).trans d,ij ▸ o⟩
  intro r
  apply Value.regular
  intro t l
  obtain ⟨z,m,i,f,o⟩ := joint t l
  have ij := BooleanTest.lit_unique o (Value.down _ (Ext.first (m.trans l)) r)
  exact ⟨z,m,ij ▸ f⟩

theorem eventually (cl : SingularProduct.Through ℵ₀ P) (p : Board L) (v : Fin 4 → I) :
    ∃ q ≤ p, ∃ b : H₁, ∀ r ≤ q, ∀ a ≥ b, ∀ u : Fin 4 → ℕ,
      (∀ i, (names L (v i) a (u i)).atCond r) → ∀ k j,
      ((lit (mark L a u k) j).atCond r ↔ (lit (L v k) j).atCond r.base) := by
  obtain ⟨q,l,s,_⟩ := enter cl p (range v) (countable_range _) p.ceiling
  exact ⟨q,l,q.ceiling,fun _ t _ g => levelRead cl t v (fun i => s (mem_range_self i)) g⟩

end Board
end Singular.Signal
end
