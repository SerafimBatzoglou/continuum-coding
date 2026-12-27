import OmegaAD.ProperFacts

/-! Capturing arbitrary sheets, including countably many promises
whose uncountable sequences of levels can be new. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Cardinal Set Neutral.Long Value
variable {P U X : Type} [Preorder P]

theorem decideRows (h : Quiet P) [Countable U] [Countable X]
    (R : U → X → Value P) (p : P) :
    ∃ q ≤ p, ∃ f : U → Set X, ∀ i x, ∀ r ≤ q, (R i x).atCond r ↔ x ∈ f i := by
  obtain ⟨q,l,t⟩ := values h (fun a : U × X => R a.1 a.2) p
  refine ⟨q,l,fun i => {x | (R i x).atCond q},?_⟩
  intro i x r k
  exact ⟨fun m => (t (i,x)).resolve_right (fun n => n r k m),Value.down _ k⟩

structure Wanted (P U : Type) [Preorder P] where
  ht : Mix.Name P I
  pay : I → ℕ → Mix.Name P ℚ
  start : U → Mix.Name P I
  dim : U → Mix.Name P ℕ
  row : U → I → Mix.Name P Leaf

def Covered (w : Wanted P U) (q : P) (x : Sheet P) :=
  (w.ht.val x.ht).atCond q ∧
  (∀ a ≤ x.ht, ∀ j, ((w.pay a j).val (x.pay a j)).atCond q) ∧
  ∃ f : U → Scroll P, range f = x.book ∧ ∀ i,
    ((w.start i).val (f i).start).atCond q ∧ ((w.dim i).val (f i).dim).atCond q ∧
    (f i).row = w.row i

theorem capture (h : Quiet P) [Countable U] (w : Wanted P U) (p : P) :
    ∃ q ≤ p, ∃ x, Covered w q x := by
  obtain ⟨b,k,d,t⟩ := w.ht.total p
  obtain ⟨r,l,s,m⟩ := names h w.start b
  obtain ⟨u,j,z,n⟩ := names h w.dim r
  let _ : Countable (Iio (inc d)) := mu_initial _
  obtain ⟨q,e,y,o⟩ := names h (fun i : Iio (inc d) × ℕ => w.pay i.1.val i.2) u
  let g (a : I) (i : ℕ) := if v : a ≤ d then y (⟨a,Pattern.below_inc.mpr v⟩,i) else 0
  let f (i : U) : Scroll P := ⟨s i,z i,w.row i⟩
  let x : Sheet P := ⟨d,g,fun a c i => dite_eq_right c.not_ge,range f,countable_range _⟩
  refine ⟨q,e.trans (j.trans (l.trans k)),x,Value.down _ (e.trans (j.trans l)) t,?_,
    f,rfl,fun i => ⟨Value.down _ (e.trans j) (m i),Value.down _ e (n i),rfl⟩⟩
  intro a v i
  change ((w.pay a i).val (g a i)).atCond q
  rw [show g a i = _ from dite_eq_left (show a ≤ d from v)]
  exact o (⟨a,Pattern.below_inc.mpr v⟩,i)

end OmegaAD.CS
