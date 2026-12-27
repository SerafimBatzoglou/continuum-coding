import OmegaAD.Tags

/-! Actual stationary preservation on the specializing order. Include
any countable family of partial ordinal functions in the hull language. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum Cardinal StationaryName Value Moore.Iteration.Skolem Set OmegaAD.Tree
variable {T : Ground} {X : Type}

theorem everything : Stationary (univ : Bits) := by
  intro C h
  obtain ⟨a,l,_⟩ := h.isCofinal (nat 0)
  exact ⟨a,l,mem_univ _⟩

namespace Tag

def decides (F : I → Cond T → Prop) : TaskSet T := by
  refine ⟨{r | (∃ j, F j r) ∨ ∀ s ≤ r, ∀ j, ¬F j s},?_⟩
  intro p
  by_cases h : ∃ s ≤ p, ∃ j, F j s
  · obtain ⟨s,k,y⟩ := h
    exact ⟨s,k,Or.inl y⟩
  exact ⟨p,le_rfl,Or.inr (fun s k j m => h ⟨s,k,j,m⟩)⟩

variable [Countable X] (F : X → I → I → Cond T → Prop)
def boundRule (p : Cond T) (b : I) : Rule (Tag T)
  | [] => ⟨{pt p,ord b},(countable_singleton _).insert _⟩
  | [ord a] => ⟨range (fun x => ds (decides (F x a))),countable_range _⟩
  | [pt r,ord i] => witnesses (fun x j => F x i j r) ord
  | _ => noneOut T

theorem bounded (u : Aux T Unit)
    (one : ∀ x i j k r s, F x i j r → F x i k s → Compatible r s → j = k)
    (p : Cond T) (b : I) {B : Bits} (st : Stationary B) :
    ∃ q ≤ p, ∃ a > b, a ∈ B ∧
      ∀ x i, i < a → ∀ j r, r ≤ q → F x i j r → j < a := by
  obtain ⟨S,H,t,h⟩ := many u (boundRule F p b) st
  have m : p ∈ H.model.pts := h [] (by simp) (Or.inl rfl)
  have l := (H.initial b).mp (h [] (by simp) (Or.inr rfl))
  obtain ⟨q,k,_,g,_⟩ := H.model.proper m finite_empty (by simp [Room])
  refine ⟨q,k,_,l,t,?_⟩
  intro x i c j r e f
  have y := (H.initial i).mpr c
  have w : (decides (F x i)).val ∈ H.model.sets :=
    ⟨_,h [ord i] (by simp [y]) (mem_range_self x : ds (decides (F x i)) ∈
      range (fun x => ds (decides (F x i)))),rfl⟩
  obtain ⟨z,n,v,d⟩ := g _ w
  have ex : ∃ j, F x i j z := v.resolve_right (fun no => no r (e.trans d) j f)
  have a : pt z ∈ S := n
  obtain ⟨j',i',f'⟩ := witness (φ := fun x j => F x i j z) (tag := ord)
    (h [pt z,ord i] (by simp [a,y])) (j := x) ex
  exact (one x i j j' _ _ f f' ⟨r,le_rfl,e.trans d⟩).trans_lt ((H.initial j').mp i')

end Tag

theorem points (u : Aux T Unit) : ClosurePoints ℵ₁ (Cond T) := by
  intro X h F one p b
  let _ : Countable X := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp h)
  obtain ⟨q,k,a,l,_,g⟩ := Tag.bounded F u one p b everything
  exact ⟨q,k,a,l,g⟩

theorem preserves (u : Aux T Unit) : Forcing.Preserves (Cond T) := by
  intro B st p q _ c h
  apply (some_at ..).mpr
  intro s l
  obtain ⟨r,k,a,g,t,v⟩ := Tag.bounded (fun _ : Unit => nextHit c) u
    (fun _ => hit_unique c) s (nat 0) st
  exact ⟨r,k,a,t,closed_hit regular_mu h (k.trans l) g (v ())⟩

theorem joint_order (u : Aux T Unit) : Joint (Cond T) := by
  intro X _ D dense down p
  let f (x : X) : TaskSet T := ⟨{q | D x q},dense x⟩
  let g : Rule (Tag T) := fun _ =>
    ⟨insert (Tag.pt p) (range (Tag.ds ∘ f)),(countable_range _).insert _⟩
  obtain ⟨S,H,_,h⟩ := Tag.many u g everything
  have i := h [] (by simp)
  obtain ⟨q,k,_,m,_⟩ := H.model.proper (p := p) (i (Or.inl rfl)) finite_empty (by simp [Room])
  refine ⟨q,k,fun x => ?_⟩
  obtain ⟨r,_,e,l⟩ := m (f x).val ⟨f x,i (Or.inr (mem_range_self x)),rfl⟩
  exact down x r q l e

end OmegaAD.Spec
