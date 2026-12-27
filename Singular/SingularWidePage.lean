import SingularWideChoice
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks
open SingularProduct.Moving (Page mark mark_lt mark_inj history place Prefix Agree)
variable {κ : Cardinal.{0}} {M t x r : Z}

def AllowedPage (M t r x : Z) :=
  x ∈ t ∧ Advance M t r ∧ ∃ a ∈ t, Advance M a t ∧
    ∃ o ∈ M, Checks.Omega belongs o ∧ FitsIn M o a
variable {W : Type 1} {α : Type} {v : Env W α} {a b c d : W → Z}

theorem synPage (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d) :
    Built v (fun w => AllowedPage (a w) (b w) (c w) (d w)) := by
  unfold AllowedPage
  repeat' first | apply synAdvance | apply synOmega | apply synFits | matrixStep

abbrev sizeOfPage (i : Page κ) := i.height.ord.toZFSet

theorem localOrd (l : Local κ M) {u : Cardinal.{0}} (e : u < κ) : u.ord.toZFSet ∈ M :=
  (l.ord (ZFSet.isOrdinal_toZFSet _)).mpr (toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr e))
theorem inWidth (l : Local κ M) (s : κ.IsSingular) (i : Page κ) : mark i.a ∈ M :=
  localOrd l (i.little s)
theorem inHeight (l : Local κ M) (s : κ.IsSingular) (i : Page κ) : sizeOfPage i ∈ M :=
  localOrd l (SingularProduct.Moving.succ_lt s (i.little s))

theorem page_iff (l : Local κ M) (u : t ∈ M) (w : r ∈ M) :
    AllowedPage M t r x ↔ ∃ i : Page κ, t = mark i.a ∧ r = sizeOfPage i ∧ x = pt i.x := by
  have o := localOrd l l.big
  have om : Checks.Omega belongs (ℵ₀ : Cardinal.{0}).ord.toZFSet := by
    rw [FiniteHeight.omega_inV,ord_aleph0]
    rfl
  constructor
  · rintro ⟨d,f,a,m,h,v,z,k,c⟩
    have eq : v = (ℵ₀ : Cardinal.{0}).ord.toZFSet :=
      ((Rows.omegaEq _).mp k).trans ((Rows.omegaEq _).mp om).symm
    subst v
    have inf := (l.fits z (l.down u m)).mp c
    rw [card_toZFSet,card_ord] at inf
    have e : t = mark a.card := ((l.step (l.down u m) u).mp h).1
    subst t
    have lt : a.card < κ := ((Order.lt_succ _).trans (ord_lt_ord.mp
      (toZFSet_mem_toZFSet_iff.mp ((l.ord (ZFSet.isOrdinal_toZFSet _)).mp u))))
    obtain ⟨y,rfl⟩ := pt_onto (μ := Order.succ a.card) d
    refine ⟨⟨a.card,inf,lt,y⟩,rfl,?_,rfl⟩
    have z' := ((l.step u w).mp f).1
    rw [mark,card_toZFSet,card_ord] at z'
    exact z'
  · rintro ⟨i,rfl,rfl,rfl⟩
    have m := localOrd l i.lt
    have h : i.a.ord.toZFSet ∈ mark i.a :=
      toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr (Order.lt_succ _))
    refine ⟨pt_in i.x,(l.step u w).mpr ⟨?_,toZFSet_mem_toZFSet_iff.mpr
      (ord_lt_ord.mpr (Order.lt_succ _))⟩,_,h,(l.step m u).mpr ⟨?_,h⟩,_,o,om,
      (l.fits o m).mpr ?_⟩
    · rw [mark,card_toZFSet,card_ord]
    · rw [card_toZFSet,card_ord]
      rfl
    · rw [card_toZFSet,card_ord,card_toZFSet,card_ord]
      exact i.inf

theorem pageEq {i j : Page κ} (h : mark i.a = mark j.a) (k : pt i.x = pt j.x) : i = j := by
  rcases i with ⟨a,u,w,x⟩
  rcases j with ⟨b,v,y,z⟩
  have e : a = b := mark_inj h
  subst b
  have e' : x = z := pt_inj k
  subst z
  rfl

end Singular.Wide
end
