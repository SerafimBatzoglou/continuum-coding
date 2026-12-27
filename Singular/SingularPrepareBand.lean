import SingularPrepareExact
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

open First (Ceiling FirstLimit step band)
variable {j : ℕ} {δ : Ordinal.{0}}

theorem Rungs.limit (h : Rungs p j ν) (o : Ordinal.omega0 < β) (k : β ≤ ν.ord) :
    ∃ μ, Ceiling β μ p := by
  induction j generalizing ν with
  | zero =>
    rw [Rungs] at h
    rw [h,ord_aleph0] at k
    exact (o.not_ge k).elim
  | succ j ih =>
    obtain ⟨a,b,c⟩ := h
    rcases le_or_gt β a.ord with l|l
    · exact ih b l
    refine ⟨a,b.info.1,l,fun γ z => ?_⟩
    rcases eq_or_ne γ 0 with e|e
    · exact Or.inl e
    exact Or.inr (c.lower _ (pos_of_ne_zero e) (z.trans_le k))

theorem bandLimit (e : aleph δ = Δ) (h : ∀ p : P, Rungs p j ν) :
    FirstLimit (Cond P ν Δ) (band δ) := by
  intro β o k p
  have reg := regularIn (fun t : P => (h t).info.2)
  have r := (h p.base).after (c := p) le_rfl reg
  refine ⟨p,le_rfl,?_⟩
  rcases le_or_gt β ν.ord with b|b
  · exact r.limit o b
  obtain ⟨n,l⟩ := First.reaches (lt_ord.mp k)
  have m : β ≤ (step δ n).ord := (lt_ord.mpr l).le
  clear l
  induction n with
  | zero =>
    rw [First.zeroStep,e] at m
    refine ⟨ν,r.info.1,b,fun γ z => ?_⟩
    rcases eq_or_ne γ 0 with a|a
    · exact Or.inl a
    exact Or.inr (collapse r.info.1 (pos_of_ne_zero a) (lt_ord.mp (z.trans_le m)).le p)
  | succ n ih =>
    rcases le_or_gt β (step δ n).ord with t|t
    · exact ih t
    rw [First.nextStep] at m
    exact ⟨step δ n,First.groundCeiling (aleph0_le_aleph _) t
      (fun _ l => Order.lt_succ_iff.mp (lt_ord.mp (l.trans_le m))) p⟩

theorem atBand [Nonempty (Cond P ν Δ)] (e : aleph δ = Δ) (h : ∀ p : P, Rungs p j ν)
    (s : #(Cond P ν Δ) ≤ Δ) : First.Initial (Cond P ν Δ) (band δ) := by
  have sm := s.trans_lt (e.symm.trans_lt (First.baseLt δ))
  have big := (aleph0_le_aleph δ).trans_lt (First.baseLt δ)
  rw [First.Initial,First.firstEq,First.identify (bandLimit e h)
    (First.manyRegular sm (First.bandSing δ) big) big]
  apply Value.ext
  intro p
  exact ⟨fun _ => trivial,fun _ => SmallName.eq_refl _ _⟩

end Singular.Wide.Prepare
end
