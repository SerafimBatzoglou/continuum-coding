import SingularPrepareRegular
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


open SingularProduct.Moving.Bound
variable {R : J → Y → Prop}

theorem omegaRegular (p : P) : RegularAt ℵ₀ p := by
  intro q _ α l h
  obtain ⟨f,d,t⟩ := h
  have sm := (mk_toType α).trans_lt (lt_ord.mp l)
  obtain ⟨v,k,w⟩ := SingularProduct.finiteValues d sm
  choose a b using w
  obtain ⟨z,j⟩ := SingularProduct.strict a (by
    rw [ord_aleph0,Ordinal.cof_omega0]
    exact sm)
  obtain ⟨s,m,i,y,e,u⟩ := t z v k
  obtain rfl := d.single s (m.trans k) _ _ _ e ((f i (a i)).down m (b i))
  exact (j i).not_ge u

def Rungs (p : P) : ℕ → Cardinal.{0} → Prop
  | 0, a => a = ℵ₀
  | j+1, a => ∃ b, Rungs p j b ∧ Next b a p

variable {j : ℕ}
theorem Rungs.down (r : Rungs p j ν) (l : q ≤ p) : Rungs q j ν := by
  induction j generalizing ν with
  | zero => exact r
  | succ j ih =>
    obtain ⟨b,h,k⟩ := r
    exact ⟨b,ih h,k.down l⟩

theorem Rungs.info (r : Rungs p j ν) : ℵ₀ ≤ ν ∧ RegularAt ν p := by
  induction j generalizing ν with
  | zero =>
    rw [Rungs] at r
    subst ν
    exact ⟨le_rfl,omegaRegular p⟩
  | succ j ih =>
    obtain ⟨b,h,k⟩ := r
    exact ⟨(ih h).1.trans k.lt.le,k.regular (ih h).1⟩

theorem initial (p : P) (j : ℕ) : ∃ q ≤ p, ∃ ν, Rungs q j ν := by
  induction j with
  | zero => exact ⟨p,le_rfl,ℵ₀,rfl⟩
  | succ j ih =>
    obtain ⟨r,l,b,a⟩ := ih
    obtain ⟨q,k,ν,m⟩ := decideNext a.info.1 r
    exact ⟨q,k.trans l,ν,b,a.down k,m⟩

theorem Rungs.restrict (r : Rungs p j ν) (t : Set.Iic p) : Rungs t j ν := by
  induction j generalizing ν with
  | zero => exact r
  | succ j ih =>
    obtain ⟨b,h,k⟩ := r
    refine ⟨b,ih h,k.lt,?_,?_⟩
    · intro β a m
      exact up (First.inclusion p) (weaken t.property (k.lower β a m))
    exact fun u _ onto => k.stop u.val u.property (reflect onto)

theorem Rungs.after (r : Rungs p j ν) {c : Cond P ν Δ} (l : c.base ≤ p)
    (reg : RegularIn ν P) : Rungs c j ν := by
  suffices aux : ∀ i b, Rungs p i b → b ≤ ν → Rungs c i b from aux j ν r le_rfl
  intro i
  induction i with
  | zero => exact fun _ h _ => h
  | succ i ih =>
    rintro b ⟨a,h,k⟩ e
    refine ⟨a,ih a h (k.lt.le.trans e),k.lt,?_,?_⟩
    · intro β y z
      exact up (proj P ν Δ) (weaken l (k.lower β y z))
    intro t m w
    exact k.stop _ (m.1.trans l) ((short reg ((mk_ord_toType _).trans_lt (k.lt.trans_le e))).mp w)

end Singular.Wide.Prepare
end
