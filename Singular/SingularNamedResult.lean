import SingularReceipt
import SingularBoundary
/-! Direct coverage over the small constructible ground. The same
bounded formula occurs in the ordinary and Boolean conclusions. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Recipe
open Continuum Language SmallName Internal Value Cardinal Ordinal Read Godel SingularProduct
variable {T : Trees} {Q : Queries}

def sentence (Q : Queries) := Shared.tau Q receipt
def Source (A x : V) := ∃ r : V, ClassOf ∅ r.val ∧ value A.val r.val = x.val

theorem recover {a m x y w : V} (h : Shared.Joint Q receipt top m a x y w) :
    Code.Works (test Q) a ∧
    (Code.Works (test Q) x ∧ Code.Works (test Q) y → x = y) ∧ Source a x := by
  rw [works,works,works]
  obtain ⟨e,_,t,_,b,k,rfl,⟨o,_,_,_,_,tr⟩,d,v⟩ := h
  have eq : m.val = site K := stageUnique tr o
  rw [eq] at d
  exact ⟨d.1,d.2,resultEval Slot.k Slot.x Slot.w (slots a.val x.val x.val b)
    (w.property.mem k) v⟩

theorem consequence (Q : Queries) (h : (sentence Q).holds (Rel (Height.At (ℵ_ (ω+1))))) :
    (∀ Y, ∃ z, Checks.Subset mem z zero ∧ ¬mem z Y) ∧
    ∃ A : V, Code.Works (test Q) A ∧ (∀ B, Code.Works (test Q) B → B = A) ∧
      ∀ x : V, Source A x := by
  rw [← succ_aleph,← height] at h
  obtain ⟨s,u,g,no⟩ := valid
  have replies (Y x y : V) : ∃ p : Reply → V,
      (Checks.Subset mem (p .real) zero ∧ ¬mem (p .real) Y) ∧
      Shared.Joint Q receipt top (p .escape) (p .index) x y (p .witness) := by
    obtain ⟨p,t⟩ := h (question zero s top u Y zero x y zero zero)
    exact ⟨p,((Shared.bodyEval Q receipt _ _).mp t g).resolve_left (no _)⟩
  obtain ⟨p,_,v⟩ := replies zero top zero
  let A := p .index
  have d := (recover v).1
  have one (B : V) (e : Code.Works (test Q) B) : B = A := by
    obtain ⟨q,_,j⟩ := replies zero B A
    exact (recover j).2.1 ⟨e,d⟩
  refine ⟨fun Y => ?_,A,d,one,fun x => ?_⟩
  · obtain ⟨q,m,_⟩ := replies Y zero zero
    exact ⟨_,m⟩
  · obtain ⟨q,_,j⟩ := replies zero x zero
    exact one _ (recover j).1 ▸ (recover j).2.2

theorem plateau (Q : Queries) (h : (sentence Q).holds (Rel (Height.At (ℵ_ (ω+1))))) :
    ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = ℵ_ (ω+1) := by
  obtain ⟨fresh,A,_,_,source⟩ := consequence Q h
  let E : V := ⟨∅,by rw [height]; exact smallEmpty (aleph0_le_aleph _)⟩
  have bound := countImage E (value A.val) (fun x => source x.val)
  have low := (fresh_iff _).mp fresh
  rw [zero_card] at low
  intro ν lo hi
  rw [← succ_aleph]
  exact le_antisymm ((power_le_power_left two_ne_zero hi).trans bound)
    (low.trans (power_le_power_left two_ne_zero lo))

theorem coverage [Nonempty (Visible T)] (l : GroundL) (pr : Properties T) :
    Transfer.Coverage receipt T := covers l (collectVisible pr)

theorem instanceFor (l : GroundL) (h : Arithmetic) (atK : 2 ^ K = Order.succ K)
    (g : Forest T) (norm : ∀ n i, (T n i).Normal) (c : Catalogue Q T) :
    ((sentence Q).holds (Rel (Height.At (ℵ_ (ω+1)))) →
      ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = ℵ_ (ω+1)) ∧
    ∃ _inst : Nonempty (Visible T), #(Visible T) ≤ ℵ_ (ω+1) ∧
    (⊥ : Value (Visible T)) < ⊤ ∧ Fol.all_forced_in ⊤ (_root_.V (Value (Visible T))) ZFC ∧
    ExactPreservation (Visible T) ∧
    (∀ (x : Obj (Visible T)) (p : Visible T),
      (x ∈ᴮ SmallName.domain K (Visible T)).atCond p ↔ HereditaryAt K x p) ∧
    Fol.boolean_realize_sentence (_root_.V (Value (Visible T))) (Bound.closed (sentence Q)) = ⊤ := by
  have pr := forForest h atK g norm
  obtain ⟨ne,nt,zfc,all⟩ := exactModel pr
  exact ⟨plateau Q,ne,pr.2.1,nt,zfc,all,exactDomain pr,
    Transfer.boolean receipt c pr (coverage l pr)⟩

end Singular.Recipe
end
