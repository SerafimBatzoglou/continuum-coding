import OmegaAD.Boost

/-! Extensional inclusion of promise names. In the presence of
Boolean mixtures, one fixed matching name need not work uniformly. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Set OmegaAD.Tree OmegaAD.Spec Neutral.Long
variable {P : Type} [Preorder P] {p q : P} {x y z : Sheet P} {Γ Δ Θ : Scroll P}

structure Same (Γ Δ : Scroll P) (p : P) : Prop where
  start : Γ.start = Δ.start
  dim : Γ.dim = Δ.dim
  agree : ∀ a q, q ≤ p → ∀ u v, Γ.Row a q u → Δ.Row a q v → u = v

namespace Same

theorem refl (Γ : Scroll P) (p : P) : Same Γ Γ p :=
  ⟨rfl,rfl,fun a q _ => (Γ.row a).single q⟩

theorem down (h : Same Γ Δ p) (k : q ≤ p) : Same Γ Δ q :=
  ⟨h.start,h.dim,fun a _ l => h.agree a _ (l.trans k)⟩

theorem trans (h : Same Γ Δ p) (k : Same Δ Θ p) : Same Γ Θ p := by
  refine ⟨h.start.trans k.start,h.dim.trans k.dim,?_⟩
  intro a q l u v i j
  obtain ⟨r,b,t,w⟩ := (Δ.row a).total q
  exact (h.agree a r (b.trans l) u t (Value.down _ b i) w).trans
    (k.agree a r (b.trans l) t v w (Value.down _ b j))

end Same

structure Refines (x y : Sheet P) (p : P) : Prop where
  ht : y.ht ≤ x.ht
  pay : ∀ a ≤ y.ht, x.pay a = y.pay a
  promises : ∀ Γ ∈ y.book, ∀ q ≤ p, ∃ r ≤ q, ∃ Δ ∈ x.book, Same Γ Δ r

namespace Refines

theorem grows (g : x.Grows y) (p : P) : Refines x y p :=
  ⟨g.1,g.2.1,fun Γ h q _ => ⟨q,le_rfl,Γ,by rw [g.2.2]; exact h,Same.refl Γ q⟩⟩

theorem refl (x : Sheet P) (p : P) : Refines x x p :=
  grows ⟨le_rfl,fun _ _ => rfl,rfl⟩ p

theorem down (h : Refines x y p) (l : q ≤ p) : Refines x y q :=
  ⟨h.ht,h.pay,fun _ k _ z => h.promises _ k _ (z.trans l)⟩

theorem trans (h : Refines x y p) (k : Refines y z p) : Refines x z p := by
  refine ⟨k.ht.trans h.ht,fun a l => (h.pay a (l.trans k.ht)).trans (k.pay a l),?_⟩
  intro Γ m q l
  obtain ⟨r,u,Δ,i,j⟩ := k.promises _ m q l
  obtain ⟨s,v,Θ,t,w⟩ := h.promises _ i r (u.trans l)
  exact ⟨s,v.trans u,Θ,t,(j.down v).trans w⟩

end Refines

abbrev Label (P : Type) [Preorder P] := Option (Sheet P)

variable (A : Value P) (R : Rel P)

def Live (u : Label P) (p : P) (x : Sheet P) :=
  u = some x ∧ A.atCond p ∧ x.Ready R p

theorem Live.down {A : Value P} {R : Rel P} {u : Label P}
    (h : Live A R u p x) (e : q ≤ p) : Live A R u q x :=
  ⟨h.1,A.down e h.2.1,h.2.2.down e⟩

def compare (u v : Label P) : Value P where
  atCond p := ∀ q ≤ p, ∀ y, Live A R v q y →
    ∃ r ≤ q, ∃ x, Live A R u r x ∧ Refines x y r
  down k h := fun _ l => h _ (l.trans k)
  regular := by
    intro p h q l y k
    obtain ⟨r,e,w⟩ := h q l
    obtain ⟨z,f,t,i,j⟩ := w _ le_rfl y (k.down e)
    exact ⟨z,f.trans e,t,i,j⟩

def system : Mix.System P (Label P) where
  le := compare A R
  top := none
  high _ _ _ _ _ h := (Option.some_ne_none _ h.1.symm).elim
  refl _ _ q _ y h := ⟨q,le_rfl,y,h,Refines.refl ..⟩
  trans := by
    intro _ _ _ _ h k q l z j
    obtain ⟨r,e,y,m,n⟩ := k q l z j
    obtain ⟨s,b,x,t,w⟩ := h r (e.trans l) y m
    exact ⟨s,b.trans e,x,t,w.trans (n.down b)⟩

end OmegaAD.CS
