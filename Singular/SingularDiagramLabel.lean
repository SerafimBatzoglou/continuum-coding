import SingularDiagramWidth
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

namespace Diagram

variable {a b d x y : O} {s : R}

open Continuum.Index (rank ofOrd rank_lt rank_ofOrd rank_inj)
open BooleanTest (lit)

abbrev limit := Order.succ K
abbrev Token := Ix limit

theorem below : K.ord < limit.ord := ord_lt_ord.mpr (Order.lt_succ _)

def token (a : O) : Token :=
  if h : a < limit.ord then ofOrd a h else ofOrd 0
    (lt_ord.mpr (by rw [Ordinal.card_zero]; exact lt_of_le_of_lt bot_le (Order.lt_succ _)))

theorem exactToken (l : a < limit.ord) : rank (token a) = a := by
  rw [token,dite_eq_left l,rank_ofOrd]

theorem fromToken (i : Token) : token (rank i) = i :=
  rank_inj (exactToken (rank_lt i))

abbrev Extra (P : Type) [Preorder P] := O → O → O → O → ℕ → Value P

def code (D : Extra P) (b x y z : O) : ℕ → Value P
  | 0 => Value.const P (width b = 0)
  | 1 => Value.const P (width b = (ℵ₀).ord)
  | 2 => Value.const P (width b = K.ord)
  | 3 => Value.const P (tag b x)
  | 4 => Value.const P (position b x < position b y)
  | k + 5 => D b x y z k

def labels (D : Extra P) : Data Token P :=
  fun i => code D (rank (i 0)) (rank (i 1)) (rank (i 2)) (rank (i 3))

variable {D : Extra P} {σ : Projection R (Board (labels D))}

def Means (σ : Projection R (Board (labels D))) (f : Path R) (a : O) (r : R) :=
  a < limit.ord ∧ Identifies σ r f (token a)

def legal (σ : Projection R (Board (labels D))) (f : Path R) (r : R) :=
  Branch σ (Board.names (labels D)) f r

def path (σ : Projection R (Board (labels D))) (a : O) :=
  branchName σ (Board.names (labels D)) (token a)

theorem Means.down {f : Path R} (e : Means σ f a r) (l : s ≤ r) : Means σ f a s :=
  ⟨e.1,fun t m => e.2 t (m.trans l)⟩

theorem path_exact (σ : Projection R (Board (labels D))) (h : a < limit.ord) (r : R) :
    Means σ (path σ a) a r := ⟨h,fun _ _ _ _ => Iff.rfl⟩

theorem refineAt {f : Path R} (q : Exact σ) (h : legal σ f r) (l : s ≤ r) :
    ∃ t ≤ s, ∃ a, Means σ f a t := by
  have hs : legal σ f s :=
    ⟨fun i u m => h.1 i u (m.trans l),fun i j e u m => h.2 i j e u (m.trans l)⟩
  obtain ⟨t,k,i,g,_⟩ := q.2.1 s f hs
  exact ⟨t,k,rank i,rank_lt i,by rwa [fromToken]⟩

end Diagram
end Singular.Signal
end
