import SingularSignalWindow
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

def moved (π : Projection R P) (M : Matrix I P) : Matrix I R :=
  fun x a n => BooleanTest.pull π (M x a n)

theorem moveCoherent (π : Projection R P) {M : Matrix I P}
    (c : Coherent M) : Coherent (moved π M) :=
  fun i j a b l r => c i j a b l (π.proj r)

def transport (over : π.ClosedOver ℵ₁) {M : Matrix I P} (F : Fusion M)
    (up : ∀ p a, ∃ q ≤ p, ∀ t ≤ q, a < F.height t) :
    Fusion (moved π M) where
  support := F.support ∘ π.proj
  count r := F.count _
  height := F.height ∘ π.proj
  raise r a := by
    obtain ⟨q,l,h⟩ := up (π.proj r) a
    obtain ⟨t,u,v⟩ := π.lift r q l
    exact ⟨t,u,h _ v⟩
  capture g anti mono := by
    obtain ⟨p,l,a,h,u⟩ := F.capture (π.proj ∘ g) (π.mono.comp_antitone anti) mono
    obtain ⟨r,c,k⟩ := keepLower over g anti l
    refine ⟨r,k,a,h,?_⟩
    intro t e x n d
    obtain ⟨q,v,i,y,b,w⟩ := u _ ((π.mono e).trans c) x n d
    obtain ⟨s,j,m⟩ := π.lift t q v
    exact ⟨s,j,i,y,b,Value.down (M y a n) m w⟩

theorem preserve [Nonempty I] [Nonempty P] [Nonempty R] {S : Type} [Preorder S]
    (cl : ShortClosed ℵ₁ P) {σ : Projection R (Board L)} (over : σ.ClosedOver ℵ₁)
    {δ : Projection S R} (cc : δ.QuotientCC ℵ₁)
    {f : Path S} {s : S} (h : Through δ (moved σ (Board.names L)) f s) :
    ∃ t ≤ s, ∃ x, Agrees δ (moved σ (Board.names L)) f t x := by
  have d : SingularProduct.Through ℵ₀ P := directedLower cl
  have c : ShortClosed ℵ₁ (Board L) := fun i g anti =>
    Board.closed d g (lt_aleph_one_iff.mp (Continuum.Index.small i)) anti.directed_ge
  exact listed h (moveCoherent _ (Board.consistent d))
    (transport over (Board.fusion L d) (by
      intro p a
      obtain ⟨q,b,_,l,_⟩ := Board.extend d p a
      exact ⟨q,b,fun t e => Board.belowCeiling (Board.Ext.longer e l)⟩)) cc (directedLower (over.closed c))
end Singular.Signal
end
