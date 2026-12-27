import SingularBlocksTruth
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Blocks
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open Ordinal
open First (bounded guard noBound band)

open SmallName Internal Value
open BooleanTest.Game (left_at right_at)
open SmallName.Compiled (t_and t_mem)
variable {P : Type} [Preorder P] [Nonempty P] {p : P}
    {β : Ordinal.{0}} {n : ℕ} {μ : Cardinal.{0}}

open First (limitValue limitSubst lowerBand High limitF limitEq)
open SingularProduct (AllReg)
open Fol
variable {x : Obj P} {d : ℕ}

def tall : ℕ → Obj P → Value P
  | 0, x => First.limitValue x
  | n+1, x => First.limitValue x ⊓ (⨆ y : Obj P, y ∈ᴮ x ⊓ tall n y)

def least (n : ℕ) (x : Obj P) :=
  tall n x ⊓ (⨅ y : Obj P, (y ∈ᴮ x)ᶜ ⊔ (tall n y)ᶜ)

theorem minimal (e : (x =ᴮ ground P β).atCond p) (h : (tall n x).atCond p) :
    (apex n).ord ≤ β := by
  induction n generalizing p x β with
  | zero =>
    have l := limitSubst e h
    apply lowerBand l
    simp only [index,Nat.cast_zero,mul_zero,aleph_zero,ord_aleph0]
    exact lt_of_mem (mem_subst (First.omegaEq _) (eq_refl _ _) l.2.1)
  | succ n ih =>
    rw [tall] at h
    obtain ⟨q,k,y,a,b⟩ := (some_at ..).mp h.2 p le_rfl
    have m := mem_subst (eq_refl _ _) (Value.down _ k e) a
    obtain ⟨t,l,γ,j,f⟩ := (mem_ground ..).mp m q le_rfl
    apply lowerBand (limitSubst e h.1)
    rw [indexNext]
    exact (ih f (Value.down _ l b)).trans_lt j

omit [Nonempty P] in
theorem high (r : AllReg P) (n : ℕ) : High P (apex n) := by
  intro β l
  let μ := max β.card ℵ₀
  have i : ℵ₀ ≤ μ := le_max_right _ _
  have k : μ < apex n := max_lt (lt_ord.mp l) (big n)
  exact ⟨_,SingularProduct.Moving.succ_lt (singular n) k,
    lt_ord.mpr ((le_max_left _ _).trans_lt (Order.lt_succ _)),
    r _ ⟨isRegular_succ i,i.trans_lt (Order.lt_succ _)⟩⟩

theorem atTop (r : AllReg P) (e : (x =ᴮ ground P (apex n).ord).atCond p) :
    (tall n x).atCond p := by
  have l := limitSubst (eq_flip e) (First.above (high r n) (big n) p)
  induction n generalizing x with
  | zero => exact l
  | succ n ih =>
    rw [tall]
    have m := mem_subst (eq_refl _ _) (eq_flip e) (mem_lt (ord_lt_ord.mpr (increases n)) p)
    have t := ih (eq_refl _ _) (First.above (high r n) (big n) p)
    exact ⟨l,(le_iSup (fun y => y ∈ᴮ x ⊓ tall n y) _) p ⟨m,t⟩⟩

theorem unique (r : AllReg P) (n : ℕ) (x : Obj P) :
    least n x = (x =ᴮ ground P (apex n).ord) := by
  apply Value.ext
  intro p
  constructor
  · intro a
    have o : (ordinalValue x).atCond p := by
      cases n with
      | zero => exact a.1.1
      | succ n => exact a.1.1.1
    apply Value.regular
    intro q k
    obtain ⟨t,l,β,e⟩ := Iteration.Prescribe.decide_ordinal x q
      ((Internal.ordinal_iff ..).mp (Value.down _ k o))
    rcases (minimal e (Value.down _ (l.trans k) a.1)).eq_or_lt with b|b
    · exact ⟨t,l,b.symm ▸ e⟩
    have no := (imp_at ..).mp ((all_at ..).mp a.2 (ground P (apex n).ord)) t (l.trans k)
      (mem_subst (eq_refl _ _) (eq_flip e) (mem_lt b t))
    exact (no t le_rfl (atTop r (eq_refl _ _))).elim
  intro e
  refine ⟨atTop r e,?_⟩
  apply (all_at ..).mpr
  intro y
  apply (imp_at ..).mpr
  intro q k m t l a
  have b := mem_subst (eq_refl _ _) (Value.down _ k e) m
  obtain ⟨u,d,β,j,c⟩ := (mem_ground ..).mp b t l
  exact j.not_ge (minimal c (Value.down _ d a))

end Singular.Wide.Blocks
end
