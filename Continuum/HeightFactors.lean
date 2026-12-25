import Continuum.BranchStability
import Continuum.RelativeChain

/-! # Factorization at every height in the finite preparation -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest
variable {θ ρ κ : Cardinal.{0}} {P R I X : Type} [Preorder P] [Preorder R]
    {π : Projection R P} {p : P} {W : X → P → Prop} {rel : X → X → Prop}

open Iteration.Prescribe (compose compose_cc closed_quotient_preserves)
open StationaryName
open FiniteHeight (base mono succ strict)
open FiniteHeight.Tower (inf regular)
variable {m i : ℕ}

theorem trivial_cc (reg : RegularHeight κ) (P : Type) [Preorder P] :
    (Projection.id P).QuotientCC κ := by
  intro p X act bad
  by_contra! no
  obtain ⟨a⟩ := Index.nonempty reg.unct.le
  obtain ⟨q,l,i,x,h,_⟩ := no p le_rfl a
  obtain ⟨r,d,e⟩ := act _ l _ _ h _ le_rfl
  let _ := reg.no_max
  obtain ⟨b,m⟩ := exists_gt i
  obtain ⟨s,u,j,y,g,k⟩ := no r (d.trans l) b
  obtain ⟨t,v,w⟩ := act _ (u.trans (d.trans l)) _ _ g _ le_rfl
  have tq := v.trans (u.trans d)
  exact bad t (tq.trans l) i j (m.trans_le k).ne x y (Value.down _ tq h) (Value.down _ v g)
    t ((v.trans u).trans e) w (le_cone.mp le_rfl)

def Factors (κ : Cardinal.{0}) (P : Type) [Preorder P] :=
  ∃ (U : Type) (_ : Preorder U) (π : Projection P U), ShortClosed κ U ∧ π.QuotientCC κ

theorem closed_factors (reg : RegularHeight κ) (cl : ShortClosed κ P) : Factors κ P :=
  ⟨P,_,Projection.id P,cl,trivial_cc reg P⟩

theorem Factors.lift (f : Factors κ P) (cc : π.QuotientCC κ) : Factors κ R := by
  obtain ⟨U,_,σ,cl,c⟩ := f
  exact ⟨U,_,compose π σ,cl,compose_cc c cc⟩

/-- At each uncountable regular height up through K, factor as a closed
order followed by a quotient with the corresponding chain condition. -/
structure Factored (m : ℕ) (P : Type) [Preorder P] : Prop where
  below : ∀ κ ≤ base m, RegularHeight κ → Factors κ P
  high : ChainCondition (base (m+1)) P

theorem Factored.start (cl : ShortClosed (base m) P) (cc : ChainCondition (base (m+1)) P) :
    Factored m P := ⟨fun _ l h => closed_factors h (Batch.shorter l cl),cc⟩

theorem Factored.points (f : Factored m P) : AllPoints P := by
  intro κ reg
  rcases le_or_gt κ (base m) with l|l
  · obtain ⟨_,_,σ,cl,c⟩ := f.below _ l reg
    exact closure_points reg σ cl c
  · have big := (succ m).ge.trans (Order.succ_le_iff.mpr l)
    exact closure_of_chain reg fun g => f.high.many g (big.trans_eq (mk_ord_toType _).symm)

theorem finite_regular (le : κ ≤ base m) (lt : ℵ₀ < κ) : RegularHeight κ := by
  induction m with
  | zero => rw [FiniteHeight.base0] at le; exact (lt.not_ge le).elim
  | succ m ih =>
    rcases le.eq_or_lt with rfl|l
    · exact regular m
    · exact ih (Order.lt_succ_iff.mp (l.trans_eq (succ m).symm))

theorem Factored.cards [Nonempty P] (f : Factored m P) (rules : Fact3) : Uncollapsed P := by
  intro κ k
  rcases le_or_gt κ (base m) with l|l
  · have reg := finite_regular l k
    obtain ⟨_,_,σ,cl,c⟩ := f.below _ l reg
    exact closed_quotient_preserves reg σ cl c
  · exact rules.chain _ (regular m) _ f.high κ ((succ m).ge.trans (Order.succ_le_iff.mpr l))

theorem Factored.descend (f : Factored m P) (π : Projection R P) (l : i ≤ m)
    (cl : ShortClosed (base (i+1)) P) (cc : π.QuotientCC (base (i+1)))
    (lo : ShortClosed (base i) R) : Factored m R := by
  constructor
  · intro κ k reg
    rcases le_or_gt κ (base i) with b|b
    · exact closed_factors reg (Batch.shorter b lo)
    · exact (f.below _ k reg).lift (widen_quotient (regular i) reg
        ((succ i).ge.trans (Order.succ_le_iff.mpr b)) cl cc)
  · exact (π.quotient_iff (regular m) f.high).mp
      (widen_quotient (regular i) (regular m) (mono (Nat.succ_le_succ l)) cl cc)

theorem Factored.safe (f : Factored m P) (rules : Fact3) (a : Lower (m+1))
    (l : i+1 ≤ m) (cl : ShortClosed (base (i+1)) P) (sz : #P ≤ base (m+1)) :
    Safe m (i+1) P := by
  have ne := nonempty_of_closed (inf _) cl
  have size := DenseSize.of_size sz
  have hp := large_power (a m (Nat.lt_succ_self _))
  exact ⟨⟨fun j k => Enumerates.keep (regular i) cl (strict k) (a j (by omega)),
    Enumerates.nice (names (inf _) (succ _) hp f.high size)⟩,ne,f.cards rules,
    fun u v _ h => Large.preserves u v h size (Large.finite (u _ h) _)⟩

end Continuum.Preparation
end
