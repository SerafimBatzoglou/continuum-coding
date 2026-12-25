import Continuum.SheetLower
import Continuum.LocalCollection

/-! # Relative end extension and lower bounds for labelled forcing histories -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
variable {P R : Type} [Preorder P] [Preorder R] {κ τ : Cardinal.{0}} {I : Type}
    {p q : P} {a c d : R} {U : Set R}

structure Ranked (R P : Type) [Preorder R] [Preorder P] (κ : Cardinal.{0})
    extends Projection R P where
  rank : R → Index κ
  mono_rank : ∀ {c a}, c ≤ a → rank a ≤ rank c

namespace Ranked
variable {G : Ranked R P κ}

def Beyond (G : Ranked R P κ) (c a : R) :=
  Compatible (G.proj c) (G.proj a) →
    G.rank a < G.rank c ∧ ∀ d ≤ c, G.proj d ≤ G.proj a → d ≤ a

theorem Beyond.trans (v : G.Beyond c a) (l : d ≤ c) : G.Beyond d a := by
  rintro ⟨q,m,n⟩
  obtain ⟨t,f⟩ := v ⟨q,m.trans (G.mono l),n⟩
  exact ⟨t.trans_le (G.mono_rank l),fun r k => f r (k.trans l)⟩

theorem Beyond.le (v : G.Beyond c a) (k : G.proj c ≤ G.proj a) : c ≤ a :=
  (v ⟨_,le_rfl,k⟩).2 c le_rfl k

def Coherent (G : Ranked R P κ) (U : Set R) :=
  ∀ a ∈ U, ∀ c ∈ U, G.rank a ≤ G.rank c → ∀ d ≤ c, G.proj d ≤ G.proj a → d ≤ a

structure Fuses (G : Ranked R P κ) (τ : Cardinal.{0}) : Prop where
  inf : ℵ₀ ≤ τ
  succ : κ = Order.succ τ
  coll : CollectsAt τ P
  lower : ∀ {U}, G.Coherent U → #U < κ → ∀ a ∈ U, ∀ p ≤ G.proj a,
    ∃ c, G.proj c ≤ p ∧ ∀ x ∈ U, G.Beyond c x

theorem Fuses.reg (s : G.Fuses τ) : RegularHeight κ := by
  rw [s.succ]
  exact ⟨isRegular_succ s.inf,s.inf.trans_lt (Order.lt_succ _)⟩

theorem Fuses.advance (s : G.Fuses τ) (l : p ≤ G.proj a) :
    ∃ c ≤ a, G.proj c ≤ p ∧ G.rank a < G.rank c := by
  have co : G.Coherent {a} := by
    rintro _ rfl _ rfl _ _ k _
    exact k
  obtain ⟨c,d,b⟩ := s.lower co (mk_lt_aleph0.trans s.reg.unct) a rfl p l
  exact ⟨c,(b a rfl).le (d.trans l),d,(b a rfl ⟨_,le_rfl,d.trans l⟩).1⟩

end Ranked

end Continuum.Preparation.Batch
end
