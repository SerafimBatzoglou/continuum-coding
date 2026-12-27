import SingularCollapse
import Mathlib.Data.Fintype.Sum
/-! Downward Π₂ reflection and the impossibility of the parameter-free
    two-height version. No large cardinal or diagram hypotheses. -/
noncomputable section
namespace SingularHull
open Cardinal Continuum Continuum.Language
variable {κ μ : Cardinal.{0}} {U E : Type} [Fintype U] [Fintype E]

theorem start (inf : ℵ₀ ≤ κ) (u : U → Height.H (Order.succ κ)) (v : E → Z) :
    ∃ s : Z, s.card ≤ κ ∧ (∀ j, v j ∈ s) ∧
      ∀ i, ∃ z : Z, z.IsTransitive ∧ (u i).val ∈ z ∧ z ⊆ s := by
  choose z tr sz mem using fun i => (u i).property
  obtain ⟨s,a,h⟩ := Height.union_small inf z (mk_lt_aleph0.le.trans inf)
    (fun i => Order.lt_succ_iff.mp (sz i))
  have b := ZFSet.lift_card_range_le (f := v)
  simp only [Cardinal.lift_id] at b
  refine ⟨s ∪ ZFSet.range v,sumSmall inf a (b.trans (mk_lt_aleph0.le.trans inf)),?_,?_⟩
  · exact fun j => ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨j,rfl⟩))
  · exact fun i => ⟨z i,tr i,mem i,fun _ m => ZFSet.mem_union.mpr (Or.inl ((h _).mpr ⟨i,m⟩))⟩

theorem shrink (inf : ℵ₀ ≤ κ) (p : Matrix (U ⊕ E)) (u : U → Height.H (Order.succ κ))
    (v : E → Z) (good : p.eval belongs (Sum.elim (Subtype.val ∘ u) v)) :
    ∃ w : E → Height.H (Order.succ κ),
      p.eval (Rel (Height.At (Order.succ κ))) (Sum.elim u w) := by
  obtain ⟨s,sz,vs,us⟩ := start inf u v
  obtain ⟨S,A,base,cap,m,eq⟩ := extend p inf sz
  have inc (n) : S n ⊆ S (n+1) := by
    rw [eq]
    exact fun _ h => ZFSet.mem_union.mpr (Or.inl h)
  have sep (n) : choices (S n) diff ⊆ S (n+1) := by
    rw [eq]
    exact fun _ h => ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_union.mpr (Or.inl h)))
  have add (n) : extra (S n) p ⊆ S (n+1) := by
    rw [eq]
    exact fun _ h => ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_union.mpr (Or.inr h)))
  have sub : s ⊆ A := fun _ h => (m _).mpr ⟨0,by rwa [base]⟩
  let a := Sum.elim (Subtype.val ∘ u) v
  have inside (i) : a i ∈ A := by
    cases i with
    | inl i =>
      obtain ⟨_,_,h,l⟩ := us i
      exact sub (l h)
    | inr j => exact sub (vs j)
  let w (j : E) : Height.H (Order.succ κ) := ⟨collapse A (v j),small inf cap _⟩
  have same : Subtype.val ∘ Sum.elim u w = collapse A ∘ a := by
    funext i
    cases i with
    | inl i =>
      obtain ⟨z,t,h,l⟩ := us i
      exact (fixes t (A := A) (fun _ b => sub (l b)) h).symm
    | inr => rfl
  refine ⟨w,(p.absolute (closedAt _) _).mpr ?_⟩
  rw [same]
  exact (reflect inc m (extensional inc m sep) p a add inside).mpr good

theorem descent (φ : PiTwo U E) (inf : ℵ₀ ≤ κ) (le : κ ≤ μ)
    (h : φ.holds (Rel (Height.At (Order.succ μ)))) :
    φ.holds (Rel (Height.At (Order.succ κ))) := by
  intro u
  let liftU (i : U) : Height.H (Order.succ μ) :=
    ⟨(u i).val,Height.mono (Order.succ_le_succ le) (u i).property⟩
  obtain ⟨w,hw⟩ := h liftU
  have big := (φ.body.absolute (closedAt _) _).mp hw
  have eq : Subtype.val ∘ Sum.elim liftU w = Sum.elim (Subtype.val ∘ u) (Subtype.val ∘ w) := by
    funext i
    cases i <;> rfl
  rw [eq] at big
  exact shrink inf φ.body u _ big

def Determines (φ : PiTwo U E) (κ : Cardinal.{0}) :=
  φ.holds (Rel (Height.At (Order.succ κ))) → 2 ^ ℵ₀ = Order.succ κ

theorem impossible (φ : PiTwo U E) (inf : ℵ₀ ≤ κ) (lt : κ < μ)
    (low : Determines φ κ) (high : Determines φ μ) :
    ¬ φ.holds (Rel (Height.At (Order.succ μ))) := by
  intro h
  have eq := (low (descent φ inf lt.le h)).symm.trans (high h)
  exact ((Order.succ_le_iff.mpr lt).trans_lt (Order.lt_succ μ)).ne eq
end SingularHull
