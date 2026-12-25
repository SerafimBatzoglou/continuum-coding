import Continuum.CombinedSchedule

/-! # The lower bound on the continuum over the prepared universe -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation LevelTree
open StationaryName Blocks Final

variable {B : Set Mu} {X I J : Type} [LinearOrder I] {L : J → LevelTree ℵ₁}
    {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J}
    {D : Plan (groundTrees (WithCohen B X) e pick)}
variable {m n : ℕ}

open FiniteHeight (base Points)
variable {T : Bottom m} {e₀ : ∀ j, Numbered (T j)} (D : Plan (JointTrees B e₀))

def projectReals : Projection D.Cond (Cohen.AddReals (Output m)) where
  proj p := p.val.base.2
  mono _ _ l := l.1.2
  lift p s l := by
    obtain ⟨q,qp,h⟩ := D.initial.lift p (p.val.base.1,s) ⟨le_rfl,l⟩
    exact ⟨q,qp,h.2⟩

def genericReal (a : Output m) (n : ℕ) := pull (projectReals D) (Value.cone (SmallName.one a n))

theorem distinctReals (a b : Output m) (ne : a ≠ b) (p : D.Cond) :
    ∃ q ≤ p, ∃ n, (genericReal D a n).atCond q ∧ ((genericReal D b n)ᶜ).atCond q := by
  obtain ⟨t,tp,n,yes,no⟩ := Cohen.separate ((projectReals D).proj p) a b ne
  obtain ⟨q,qp,l⟩ := (projectReals D).lift _ _ tp
  refine ⟨q,qp,n,fun r h => ⟨r,le_rfl,h.trans
    (l.trans ((SmallName.one_le ..).mpr yes))⟩,?_⟩
  intro r rq hit
  obtain ⟨s,sr,k⟩ := hit ((projectReals D).proj r) le_rfl
  have st := sr.trans (((projectReals D).mono rq).trans l)
  have v := st (b,n) (by simp [Cohen.supp,no])
  exact Bool.false_ne_true (Option.some.inj ((v.trans no).symm.trans
    ((SmallName.one_le ..).mp k)))

theorem fresh_real (cc : ChainCondition (length m) D.Cond)
    (Y : Points m → ℕ → Value D.Cond) :
    ∃ b, ∀ i p, ¬ ∀ k, Same p (genericReal D b k) (Y i k) := by
  let H (i : Points m) (b : Output m) (p : D.Cond) :=
    ∀ k, Same p (genericReal D b k) (Y i k)
  have bound (i : Points m) : ∃ a : Output m, ∀ b p, H i b p → b < a := by
    let U := {b | ∃ p, H i b p}
    choose p h using fun b : U => b.property
    have sz : #U < length m := by
      by_contra! big
      obtain ⟨a,b,ne,r,u,v⟩ := cc.many p big
      obtain ⟨s,l,k,w,d⟩ := distinctReals D a.val b.val (fun e => ne (Subtype.ext e)) r
      exact d s le_rfl ((h b k s (l.trans v)).mpr ((h a k s (l.trans u)).mp w))
    obtain ⟨a,ha⟩ := (Final.regular m).strict_bound sz Subtype.val
    exact ⟨a,fun b p h => ha ⟨b,p,h⟩⟩
  choose f hf using bound
  have small : #(Points m) < length m :=
    (mk_ord_toType _).trans_lt (FiniteHeight.strict (Nat.lt_succ_self _))
  obtain ⟨b,hb⟩ := (Final.regular m).strict_bound small f
  exact ⟨b,fun i p h => lt_asymm (hb i) (hf i b p h)⟩

end Continuum.Iteration.Prescribe
end
