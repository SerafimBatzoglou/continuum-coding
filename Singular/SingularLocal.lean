import SingularProgramExists
import SingularNamedResult
noncomputable section
namespace Singular.Ranks
open Continuum Language Godel Syntax Cardinal Ordinal
variable {μ : Cardinal.{0}} {M x y : Z}

structure Local (μ : Cardinal.{0}) (M : Z) : Prop where
  big : ℵ₀ < μ
  domain : ∀ x, x ∈ M ↔ Height.At μ x

theorem siteLocal (h : Recipe.GroundL) : Local K (site K) := by
  have hi : ℵ₀ < K := by
    rw [← aleph_zero]
    exact aleph_lt_aleph.mpr omega0_pos
  refine ⟨hi,fun x => (site_eq hi).trans ⟨And.right,fun m => ⟨h x ?_,m⟩⟩⟩
  rw [height]
  exact Height.mono (Order.le_succ K) m

variable (l : Local μ M)
include l

theorem Local.down (a : x ∈ M) (b : y ∈ x) : y ∈ M :=
  (l.domain _).mpr (Height.down ((l.domain _).mp a) b)

theorem Local.ord (o : x.IsOrdinal) : x ∈ M ↔ x ∈ μ.ord.toZFSet := by
  rw [l.domain,ordMem o]
  constructor
  · rintro ⟨t,tr,lt,m⟩
    exact (ZFSet.card_mono (show x ⊆ t from fun _ k => tr _ m k)).trans_lt lt
  · intro h
    let κ := max ℵ₀ x.card
    have b : κ < μ := max_lt l.big h
    exact Height.mono (Order.succ_le_iff.mpr b)
      (smallOrd (le_max_left _ _) o (le_max_right _ _))

theorem Local.point (i : I μ) : pt i ∈ M :=
  (l.ord (ZFSet.isOrdinal_toZFSet _)).mpr (pt_in i)

theorem Local.shrink {α : Type} [Fintype α] (u : α → Z) (b : ∀ i, u i ∈ M)
    {P : (α ⊕ Unit → Z) → Prop} (syn : Built (base (α ⊕ Unit)) P) (w : Z)
    (h : P (Sum.elim u (fun _ => w))) :
    ∃ t ∈ M, P (Sum.elim u (fun _ => t)) := by
  classical
  choose κ inf lt sm using fun i => localBound l.big ((l.domain _).mp (b i))
  let χ := max ℵ₀ (Finset.univ.sup κ)
  have lo : ℵ₀ ≤ χ := le_max_left _ _
  have hi : χ < μ := max_lt l.big
    ((Finset.sup_lt_iff (aleph0_pos.trans l.big)).mpr (fun i _ => lt i))
  let d : α → Height.H (Order.succ χ) := fun i =>
    ⟨u i,Height.mono (Order.succ_le_succ (show κ i ≤ χ from le_max_of_le_right
      (Finset.le_sup (f := κ) (Finset.mem_univ i)))) (sm i)⟩
  obtain ⟨F,g⟩ := liftToMatrix syn
  obtain ⟨r,k⟩ := (smallWitness lo F d).mpr ⟨fun _ => w,(g _).mpr h⟩
  have a := (Matrix.absolute (closedAt _) _ _).mp k
  have e : Subtype.val ∘ Sum.elim d r = Sum.elim u (fun _ => (r ()).val) := by
    funext i
    rcases i with j|⟨⟩ <;> rfl
  rw [e] at a
  exact ⟨_,(l.domain _).mpr (Height.mono (Order.succ_le_iff.mpr hi) (r ()).property),
    (g _).mp a⟩

end Singular.Ranks
end
