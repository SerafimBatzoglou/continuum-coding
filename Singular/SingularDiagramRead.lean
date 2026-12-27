import SingularDiagramLabel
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

variable {D : Extra P} {σ : Projection R (Board (labels D))} {f g h i : Path R} {z : O}

def Read (σ : Projection R (Board (labels D))) (r : R) (f g h i : Path R) (k : ℕ) (j : Bool) :=
  Eventually σ r ![f,g,h,i] k j

theorem Read.down {k : ℕ} {j : Bool} (e : Read σ r f g h i k j) (l : s ≤ r) :
    Read σ s f g h i k j := fun _ m => e _ (m.trans l)

theorem read_iff (q : Exact σ) (ef : Means σ f b r) (eg : Means σ g x r)
    (eh : Means σ h y r) (ei : Means σ i z r) (k : ℕ) (j : Bool) :
    Read σ r f g h i k j ↔ (lit (code D b x y z k) j).atCond (σ.proj r).base := by
  have e : ∀ n, Identifies σ r (![f,g,h,i] n) (![token b,token x,token y,token z] n) := by
    intro n
    fin_cases n
    · exact ef.2
    · exact eg.2
    · exact eh.2
    exact ei.2
  apply (q.2.2 _ _ _ e k j).trans
  change (lit (code D (rank (token b)) (rank (token x)) (rank (token y)) (rank (token z)) k)
    j).atCond (σ.proj r).base ↔ _
  rw [exactToken ef.1,exactToken eg.1,exactToken eh.1,exactToken ei.1]

def Fits (σ : Projection R (Board (labels D))) (F : O → Path R) (f : Path R) (d : O) (r : R) :=
  (d = 0 ∧ Read σ r f f f f 0 true) ∨
  (d = (ℵ₀).ord ∧ Read σ r f f f f 1 true) ∨
  (d = K.ord ∧ Read σ r f f f f 2 true) ∨
  ∃ y, Next y d ∧ Read σ r f (F y) f f 3 true

variable {F : O → Path R}

theorem Fits.down (m : Fits σ F f d r) (l : s ≤ r) : Fits σ F f d s := by
  rcases m with ⟨t,e⟩|⟨t,e⟩|⟨t,e⟩|⟨u,t,e⟩
  · exact .inl ⟨t,e.down l⟩
  · exact .inr (.inl ⟨t,e.down l⟩)
  · exact .inr (.inr (.inl ⟨t,e.down l⟩))
  exact .inr (.inr (.inr ⟨u,t,e.down l⟩))

theorem fits_iff (q : Exact σ) (e : Means σ f b r) (u : ∀ x < d, Means σ (F x) x r) :
    Fits σ F f d r ↔ d = width b := by
  have c := read_iff q e e e e
  have z : Read σ r f f f f 0 true ↔ width b = 0 := c 0 true
  have o : Read σ r f f f f 1 true ↔ width b = (ℵ₀).ord := c 1 true
  have k : Read σ r f f f f 2 true ↔ width b = K.ord := c 2 true
  have g (x : O) (l : x < d) : Read σ r f (F x) f f 3 true ↔ tag b x :=
    read_iff q e (u x l) e e 3 true
  constructor
  · rintro (⟨t,v⟩|⟨t,v⟩|⟨t,v⟩|⟨x,t,v⟩)
    · exact t.trans (z.mp v).symm
    · exact t.trans (o.mp v).symm
    · exact t.trans (k.mp v).symm
    exact ((next_iff t.1).mp t).trans
      (congrArg Cardinal.ord ((g x t.2.2.1).mp v).symm)
  rintro rfl
  rcases width_cases e.1 with t|t|t|⟨x,l,h,v⟩
  · exact .inl ⟨t,z.mpr t⟩
  · exact .inr (.inl ⟨t,o.mpr t⟩)
  · exact .inr (.inr (.inl ⟨t,k.mpr t⟩))
  exact .inr (.inr (.inr ⟨x,(next_iff h).mpr v,(g x l).mpr (Cardinal.ord_injective v)⟩))

end Diagram
end Singular.Signal
end
