import OmegaAD.Prolong

/-! Promise names over an arbitrary earlier order. A level is a
countable collection of sets of words, hence real coded. Different
levels may be decided by different earlier conditions. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Cardinal Value Set OmegaAD.Tree OmegaAD.Spec Neutral.Long
open Continuum.Iteration.ListName (prod)

abbrev Leaf := {V : Set (Req ℕ) // V.Countable}
structure Scroll (P : Type) [Preorder P] where
  start : I
  dim : ℕ
  row : I → Mix.Name P Leaf

structure Sheet (P : Type) [Preorder P] where
  ht : I
  pay : I → ℕ → ℚ
  off : ∀ a > ht, ∀ x, pay a x = 0
  book : Set (Scroll P)
  few : book.Countable

variable {P : Type} [Preorder P] {p q : P} {a b d : I} {R : Rel P}

theorem leaf_size : #Leaf ≤ Forcing.Lambda := by
  have h : #(Req ℕ) ≤ Forcing.Lambda := by
    rw [Req,mk_set]
    exact power_le_power_left two_ne_zero (mk_le_aleph0.trans aleph0_lt_aleph_one.le)
  let f (u : Leaf) := Spec.sub u.property
  have j : Function.Injective f := fun _ _ e => Subtype.ext
    (congrArg (fun z : Spec.Sub (Req ℕ) => z.val) e)
  exact (mk_le_of_injective j).trans (Spec.count h)

theorem scroll_size (cc : ChainCondition (Order.succ ℵ₁) P) (s : #P ≤ Forcing.Lambda) :
    #(Scroll P) ≤ Forcing.Lambda := by
  let f (Γ : Scroll P) := (Γ.start,Γ.dim,Γ.row)
  have inj : Function.Injective f := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    simpa [f] using h
  exact (mk_le_of_injective inj).trans (prod FS.inf Spec.mu
    (prod FS.inf (mk_le_aleph0.trans FS.inf)
      (Spec.functions (mk_ord_toType _).le (name_count cc s leaf_size))))

theorem sheet_size (cc : ChainCondition (Order.succ ℵ₁) P) (s : #P ≤ Forcing.Lambda) :
    #(Sheet P) ≤ Forcing.Lambda := by
  let f (x : Sheet P) := (x.ht,x.pay,Spec.sub x.few)
  have inj : Function.Injective f := by
    intro x y h
    obtain ⟨e,g⟩ := Prod.mk.inj h
    obtain ⟨i,j⟩ := Prod.mk.inj g
    have l : x.book = y.book := congrArg (fun z : Spec.Sub (Scroll P) => z.val) j
    cases x
    cases y
    congr
  exact (mk_le_of_injective inj).trans (prod FS.inf Spec.mu (prod FS.inf
    (Spec.functions (mk_ord_toType _).le (Spec.functions
      (mk_le_aleph0.trans aleph0_lt_aleph_one.le) (mk_le_aleph0.trans FS.inf)))
    (Spec.count (scroll_size cc s))))

namespace Scroll
variable (Γ : Scroll P)
def Row (a : I) (p : P) (u : Leaf) := ((Γ.row a).val u).atCond p

structure Legal (a : I) (u : Leaf) : Prop where
  blank : a < Γ.start → u.val = ∅
  live : Γ.start ≤ a → u.val.Nonempty
  disperses : ∀ H ∈ u.val, Dispersed H
  shape : ∀ H ∈ u.val, ∀ w ∈ H, w.n = Γ.dim ∧ w.Legal a ∧ Function.Injective w.node

def Projects (R : Rel P) (a b : I) (q : P) (f : ℕ → ℕ) :=
  ∀ x, (R a (f x) b x).atCond q

structure Good (R : Rel P) (p : P) : Prop where
  pos : 0 < Γ.dim
  valid : ∀ q ≤ p, ∀ a u, Γ.Row a q u → Γ.Legal a u
  coherent : ∀ q ≤ p, ∀ a b, Γ.start ≤ a → a < b → ∀ u v,
    Γ.Row a q u → Γ.Row b q v → ∀ f, Projects R a b q f →
      (fun H => Word.map f '' H) '' v.val = u.val

theorem Good.down {Γ : Scroll P} (h : Γ.Good R p) (e : q ≤ p) : Γ.Good R q :=
  ⟨h.pos,fun _ k => h.valid _ (k.trans e),fun _ k => h.coherent _ (k.trans e)⟩

theorem decide (h : Joint P) (d : I) (p : P) :
    ∃ q ≤ p, ∀ a ≤ d, ∃ u, Γ.Row a q u := by
  let _ : Countable (Iio (inc d)) := mu_initial _
  obtain ⟨q,e,t⟩ := h (Iio (inc d)) (fun a q => ∃ u, Γ.Row a.val q u)
    (fun a => (Γ.row a.val).total)
    (fun _ _ _ l ⟨u,m⟩ => ⟨u,Value.down _ l m⟩) p
  exact ⟨q,e,fun a k => t ⟨a,Pattern.below_inc.mpr k⟩⟩

end Scroll
end OmegaAD.CS
