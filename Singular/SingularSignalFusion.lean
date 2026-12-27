import SingularSignalNames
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

/-- The concrete directed union followed by a new level has exactly the
required capture property. The chosen height need not be a limit level. -/
def fusion (L : Data I P) (cl : SingularProduct.Through ℵ₀ P) : Fusion (names L) where
  support := Board.s
  count p := mk_le_aleph0_iff.mpr p.tiny.to_subtype
  height := Board.ceiling
  raise p a := by
    obtain ⟨q,l,_,d,_⟩ := extend cl p a
    exact ⟨q,l,belowCeiling d⟩
  capture g anti _ := by
    obtain ⟨z,l⟩ := cl (Board.base ∘ g) mk_le_aleph0
      (((head L).mono.comp_antitone anti).directed_ge)
    obtain ⟨p,_,h,j⟩ := combine g anti.directed_ge l
    obtain ⟨a,k⟩ := SingularProduct.strictBound
      (show RegularHeight ℵ₁ from ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩)
      (mk_le_aleph0.trans_lt aleph0_lt_aleph_one) (Board.ceiling ∘ g)
    obtain ⟨q,e,v,d,_⟩ := extend cl p a
    refine ⟨q,fun i => e.trans (h i),a,k,?_⟩
    intro t b x u w
    obtain ⟨r,o,c,_,f⟩ := w t le_rfl
    obtain ⟨y,s,m⟩ := Ext.onto (o.trans b) x c a d
    obtain ⟨n,i⟩ := mem_iUnion.mp ((v.trans j).le s)
    have eq := m.symm.trans f
    rw [← eq]
    exact ⟨r,o,n,y,i,Value.down _ (o.trans b) (here s d)⟩

theorem allListed [Nonempty I] (cl : SingularProduct.Through ℵ₀ P)
    {π : Projection R (Board L)} (cc : π.QuotientCC ℵ₁)
    {r : R} {f : Path R} (h : Through π (names L) f r) :
    ∃ s ≤ r, ∃ x, Agrees π (names L) f s x :=
  listed h (consistent cl) (fusion L cl) cc (closed cl)

end Board
end Singular.Signal
end
