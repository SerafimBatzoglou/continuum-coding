import Continuum.AdjustmentProduct

/-! # Hitting every earlier subset name by the next partial function -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {m n : ℕ}

structure Hits (P : Type) [Preorder P] (κ : Cardinal.{0}) (I : Type) where
  R : Index κ → I → Value P
  single : ∀ i x y p, (R i x).atCond p → (R i y).atCond p → x = y
  onto : ∀ x p, ∃ q ≤ p, ∃ i, (R i x).atCond q

def Hits.select (h : Hits P κ I) (a : I → Value P) (i : Index κ) :=
  ⨆ t, h.R i t ⊓ a t

theorem Hits.eval (h : Hits P κ I) {i x p} (t : (h.R i x).atCond p)
    (a : I → Value P) : (h.select a i).atCond p ↔ (a x).atCond p := by
  constructor
  · intro v
    apply Value.regular
    intro q l
    obtain ⟨r,k,y,b,m⟩ := (some_at ..).mp v q l
    obtain rfl := h.single _ y x r b (Value.down _ (k.trans l) t)
    exact ⟨r,k,m⟩
  · exact fun v => pick_at x ⟨t,v⟩

theorem hit {i : ℕ} (l : i ≤ n) (sz : #I ≤ width i) :
    Nonempty (Hits (Forcing n) (height i) I) := by
  cases i with
  | zero =>
    obtain ⟨e⟩ : Nonempty (I ↪ Index (height 0)) :=
      (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
    exact ⟨fun j x => Value.const _ (e x = j),fun _ _ _ _ a b =>
      e.injective (Eq.trans a (Eq.symm b)),fun x p => ⟨p,le_rfl,e x,rfl⟩⟩
  | succ i =>
    let j : Fin n := ⟨i,l⟩
    obtain ⟨e⟩ : Nonempty (I ↪ Set (Index (width i))) := (le_def _ _).mp (by
      rw [mk_set,show #(Index (width i)) = width i from mk_ord_toType _]; exact sz)
    let R (k : Next (width i)) (x : I) := Value.close (P := Forcing n) fun p =>
      (k,e x) ∈ (p j).graph
    refine ⟨⟨R,?_,?_⟩⟩
    · intro k x y p a b
      obtain ⟨q,u,c⟩ := a p le_rfl
      obtain ⟨r,v,d⟩ := b q u
      exact e.injective ((r j).single (v j c) d)
    · intro x p
      obtain ⟨q,k,t,u⟩ := Adjust.hit (infinite i) (p j) (e x)
      let b := Function.update p j q
      have eq : b j = q := Function.update_self ..
      refine ⟨b,?_,t,fun r v => ⟨r,le_rfl,v j (by rw [eq]; exact u)⟩⟩
      intro z
      by_cases d : z = j
      · rw [d,eq]; exact k
      · rw [show b z = p z from Function.update_of_ne d ..]

theorem lists {i : ℕ} (l : i < n) : Enumerates (Forcing n) (height i) (height (i+1)) := by
  let Z := Set (Index (height i) × First n i)
  have sz : #Z ≤ width (i+1) := by
    rw [width,mk_set]
    exact power_le_power_left (show (2 : Cardinal.{0}) ≠ 0 from two_ne_zero) (Iteration.ListName.prod (infinite _)
      ((mk_ord_toType _).le.trans (height_le _)) (small_first n i))
  obtain ⟨h⟩ := hit (n := n) (i := i+1) l sz
  let f := (cut n i).symm
  refine ⟨fun j k => h.select (fun S => read f S k) j,fun a p => ?_⟩
  obtain ⟨q,k,S,e⟩ := read_subset (height_reg i) (tail_closed n i)
    ((small_first n i).trans_lt (Order.lt_succ _))
    ((mk_ord_toType _).le.trans_lt ((height_le i).trans_lt (Order.lt_succ _))) f a p
  obtain ⟨r,d,j,b⟩ := h.onto S q
  exact ⟨r,d.trans k,j,fun t s u =>
    (h.eval (Value.down _ u b) _).trans (e t s (u.trans d))⟩

end Continuum.Preparation.Batch
end
