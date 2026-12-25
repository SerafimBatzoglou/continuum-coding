import Continuum.TrackedFronts

/-! # Extending all active labels and introducing a complete new set at each stage -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


namespace Stage
variable {a c d : Stage P θ ρ I} {u : Set I} {τ : Cardinal.{0}}
local notation "G" => ranked P θ ρ I

variable {W : Index θ → Stage P θ ρ I → Lines P θ ρ u → Prop} {t : Index θ}

def Fresh (t : Index θ) (d : Stage P θ ρ I) (Y : Lines P θ ρ u) :=
  ∀ b k, Y b (t,k) = d.top b.val k

def Acts (a : Stage P θ ρ I) (W : Index θ → Stage P θ ρ I → Lines P θ ρ u → Prop) :=
  ∀ t c, c ≤ a → ∀ X, Valid c X → ∃ d ≤ c, ∃ Y,
    Valid d Y ∧ Fresh t d Y ∧ W t d Y ∧
      ∀ b l, l.1 < t → Agree d.first c.height (X b l) (Y b l)

def Meets (W : Index θ → Stage P θ ρ I → Lines P θ ρ u → Prop)
    (t : Index θ) (F : Trace a u) :=
  ∀ d ∈ F.front.labels, Fresh t d (F.line d) ∧ W t d (F.line d)

def Follows (H : Iio t → Trace a u) (d : Stage P θ ρ I) (Y : Lines P θ ρ u) :=
  History Subtype.val H → Above H d ∧ ∀ j, Continues j.val (H j) d Y

theorem Acts.one (w : Acts a W) (s : Resources P θ ρ) (f : (G).Fuses τ)
    (gap : θ < ρ) (sub : u ⊆ a.support) (H : Iio t → Trace a u) (l : p ≤ a.first) :
    ∃ d ≤ a, d.first ≤ p ∧ a.height < d.height ∧ ∃ Y,
      Valid d Y ∧ Fresh t d Y ∧ W t d Y ∧ Follows H d Y := by
  have ex : ∃ c ≤ a, c.first ≤ p ∧ a.height < c.height ∧ ∃ X : Lines P θ ρ u,
      Valid c X ∧ Follows H c X := by
    by_cases v : History Subtype.val H
    · obtain ⟨c,ca,le,above⟩ := v.ordered.lower f ((Index.small t).trans gap) l
      obtain ⟨b,k,e,lt⟩ := f.advance (le_refl c.first) (a := c)
      have up : Above H b := fun j x m => (above j x m).trans k
      obtain ⟨X,z,y⟩ := v.extend s f.reg sub (Index.small t) (k.trans ca) up
      exact ⟨b,k.trans ca,e.trans le,ca.height.trans_lt lt,X,z,fun _ => ⟨up,y⟩⟩
    obtain ⟨c,d,e,k⟩ := f.advance (a := a) l
    exact ⟨c,d,e,k,fun b l => c.top b.val l.2,fun _ _ => .entry _ _ _ _,
      fun g => False.elim (v g)⟩
  obtain ⟨c,ca,le,tall,X,g,y⟩ := ex
  obtain ⟨d,k,Y,z,h,m,v⟩ := w t c ca X g
  refine ⟨d,k.trans ca,k.first.trans le,tall.trans_le k.height,Y,z,h,m,fun ok =>
    ⟨fun j x n => ((y ok).1 j x n).trans k,?_⟩⟩
  intro j x n q i r b l e
  have lt := ((y ok).1 j x n ⟨q,i.trans k.first,r⟩).1
  exact ((y ok).2 j x n q (i.trans k.first) r b l e).trans
    (((v b l (e.trans_lt j.property)).down i).cut lt.le)



theorem Acts.front (w : Acts a W) (s : Resources P θ ρ) (f : (G).Fuses τ)
    (gap : θ < ρ) (sub : u ⊆ a.support) (t : Index θ) (H : Iio t → Trace a u) :
    ∃ F : Trace a u, Meets W t F ∧ ∀ d ∈ F.front.labels, Follows H d (F.line d) := by
  let A d Y := Valid d Y ∧ Fresh t d Y ∧ W t d Y ∧ Follows H d Y
  let S := {q | ∃ d ≤ a, d.first = q ∧ a.height < d.height ∧ ∃ Y, A d Y}
  obtain ⟨U,small,anti,pred⟩ := antichain S
  choose z below eq tall g using fun i : U => small i.property
  have e (d : Stage P θ ρ I) : ∃ Y : Lines P θ ρ u, d ∈ range z → A d Y := by
    by_cases h : d ∈ range z
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨Y,v⟩ := g i
      exact ⟨Y,fun _ => v⟩
    exact ⟨fun b l => d.top b.val l.2,fun m => False.elim (h m)⟩
  choose X valid using e
  let F : (G).Front a := {
    labels := range z
    below := by rintro _ ⟨i,rfl⟩; exact ⟨below i,tall i⟩
    unique := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ co
      change Compatible (z i).first (z j).first at co
      rw [eq,eq] at co
      exact congrArg z (Subtype.ext (by
        by_contra n
        exact anti i.property j.property n co))
    pred := by
      intro p l
      obtain ⟨d,k,e,m,g⟩ := w.one s f gap sub H l
      obtain ⟨r,n,q,y,v⟩ := pred d.first ⟨d,k,rfl,m,g⟩
      let i : U := ⟨r,n⟩
      exact ⟨_,mem_range_self i,q,y.trans e,show q ≤ (z i).first by rwa [eq]⟩ }
  exact ⟨⟨F,X,fun d m => (valid d m).1⟩,fun d m =>
    ⟨(valid d m).2.1,(valid d m).2.2.1⟩,fun d m => (valid d m).2.2.2⟩



theorem Acts.history (w : Acts a W) (s : Resources P θ ρ) (f : (G).Fuses τ)
    (gap : θ < ρ) (sub : u ⊆ a.support) :
    ∃ H : Index θ → Trace a u, History id H ∧ ∀ t, Meets W t (H t) := by
  choose next meets follow using w.front s f gap sub
  let H := wellFounded_lt.fix (C := fun _ : Index θ => Trace a u)
    (fun i prev => next i (fun j => prev j.val j.property))
  have eq (i) : H i = next i (fun j => H j.val) := WellFounded.fix_eq _ _ _
  have aux (j : Index θ) : ∀ i < j, (H j).front.Follows (H i).front ∧
      ∀ d ∈ (H j).front.labels, Continues i (H i) d ((H j).line d) := by
    induction j using WellFounded.induction (wellFounded_lt (α := Index θ)) with
    | h j ih =>
      have v : History Subtype.val (fun i : Iio j => H i.val) :=
        ⟨fun i k t => (ih k.val k.property i.val t).1,
         fun i k t => (ih k.val k.property i.val t).2⟩
      intro i t
      rw [eq j]
      exact ⟨fun d m => (follow j _ d m v).1 ⟨i,t⟩,
        fun d m => (follow j _ d m v).2 ⟨i,t⟩⟩
  exact ⟨H,⟨fun i j t => (aux j i t).1,fun i j t => (aux j i t).2⟩,
    fun i => by rw [eq i]; exact meets _ _⟩

end Stage
end Continuum.Preparation.Batch.Grove
end
