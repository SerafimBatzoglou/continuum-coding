import SingularBlocksBag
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

open First (env groundCeiling)
theorem selected (n : ℕ) (inf : ℵ₀ ≤ κ) (cap : Collects κ P)
    (x : Unit ⊕ Param.Test → Candidates κ P) (y : Reply → Candidates κ P) :
    truth (sentence n).body (env x y) =
      ((ordinalValue (x (.inl ())).val) ⊓
        (((x (.inr (.inl false))).val =ᴮ ground P Ordinal.omega0) ⊓
         ((x (.inr (.inl false))).val ∈ᴮ (x (.inl ())).val)))ᶜ ⊔
      (truth (low n key (ask (.inl false)) (give .escape)) (env x y) ⊔ truth phi.body (env x y)) := by
  rw [sentence,First.guard,truth_imp,t_and,t_and,truth_ordinal,truth_omega _ _ inf cap
    (x (.inr (.inl false))).property,t_mem,truth_or]
  rfl

theorem answer (cap : Collects (apex n) P)
    (sup : Tickets.Supply (apex n) P) : Transfer.Answered P (apex n) (sentence n) := by
  have inf := (big n).le
  intro x p
  let k := (x (.inl ())).val
  let o := (x (.inr (.inl false))).val
  let chk := ordinalValue k ⊓ ((o =ᴮ ground P Ordinal.omega0) ⊓ (o ∈ᴮ k))
  obtain ⟨q,l,g|g⟩ := Value.casesAt chk p
  · have ord := (Internal.ordinal_iff ..).mp g.1
    have dom := (x (.inl ())).property.in_domain inf cap le_rfl q
    obtain ⟨r,d,β,lt,e⟩ := (mem_ground ..).mp (small_ord inf cap _ ord dom) q le_rfl
    have sm := Order.lt_succ_iff.mp (lt_ord.mp lt)
    have oβ : Ordinal.omega0 < β := lt_of_mem (mem_subst
      (Value.down _ d g.2.1) e (Value.down _ d g.2.2))
    rcases lt_trichotomy β (apex n).ord with b|b|b
    · obtain ⟨w,a⟩ := bag inf r oβ sm b
      refine ⟨r,d.trans l,fun _ => w,?_⟩
      rw [← env,selected n inf cap]
      exact right_at (left_at (a _ le_rfl _ _ _ _ _ e (Value.down _ d g.2.1) rfl))
    · subst β
      obtain ⟨t,j,y,u⟩ := Param.answers inf cap sup (x ∘ Sum.inr) r
      refine ⟨t,j.trans (d.trans l),y,?_⟩
      rw [← env,selected n inf cap]
      apply right_at
      apply right_at
      apply truth_subst _ u
      rintro ((_ | _) | _)
      · exact eq_trans (eq_trans (Zone.domainEq t) (BoolSet.nameOrd _ t))
          (eq_flip (Value.down _ j e))
      · exact eq_refl _ _
      · exact eq_refl _ _
    · have h := groundCeiling inf b (fun _ m => (Ordinal.card_le_card m.le).trans sm) r
      obtain ⟨w,a⟩ := small n inf sm h
      refine ⟨r,d.trans l,fun _ => w,?_⟩
      rw [← env,selected n inf cap]
      exact right_at (left_at (a _ le_rfl _ _ _ _ _ e (Value.down _ d g.2.1) rfl))
  · refine ⟨q,l,fun _ => x (.inl ()),?_⟩
    rw [← env,selected n inf cap]
    exact left_at g


theorem force (cap : Collects (apex n) P) (sup : Tickets.Supply (apex n) P) :
    truth (sentence n).relative (fun _ => SmallName.domain (apex n) P) = ⊤ :=
  Transfer.relative (big n).le cap (answer cap sup)

end Singular.Wide.Blocks
end
