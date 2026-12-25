import Continuum.SheetHistory

/-! # Transferring a functional decision at one label to its projection -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
variable {P R : Type} [Preorder P] [Preorder R] {κ τ : Cardinal.{0}} {I : Type}
    {p q : P} {a c d : R} {U : Set R}

namespace Ranked
variable {G : Ranked R P κ}

variable {J : Type} {F : J → R → Prop} {f : Front G a}

def Settled (F : J → R → Prop) (c : R) :=
  (∃ j x, c ≤ x ∧ F j x) ∨ ∀ j x, Compatible c x → ¬ F j x

def Unique (F : J → R → Prop) :=
  ∀ j k x y, F j x → F k y → Compatible x y → j = k

theorem settle (F : J → R → Prop) (c : R) : ∃ d ≤ c, Settled F d := by
  by_cases e : ∃ j x, Compatible c x ∧ F j x
  · obtain ⟨j,x,⟨d,l,k⟩,g⟩ := e
    exact ⟨d,l,Or.inl ⟨j,x,k,g⟩⟩
  exact ⟨c,le_rfl,Or.inr fun j x h g => e ⟨j,x,h,g⟩⟩

def Front.reports (f : Front G a) (F : J → R → Prop) (j : J) (p : P) :=
  ∃ x ∈ f.labels, p ≤ (G.proj x) ∧ ∃ y, x ≤ y ∧ F j y

theorem Front.single (f : Front G a) (one : Unique F) (j k : J) (p q : P)
    (m : f.reports F j p) (n : f.reports F k q) (h : Compatible p q) : j = k := by
  obtain ⟨x,u,l,v,r,t⟩ := m
  obtain ⟨y,w,d,z,e,g⟩ := n
  obtain ⟨s,b,c⟩ := h
  obtain rfl := f.unique x u y w ⟨s,b.trans l,c.trans d⟩
  exact one _ _ _ _ t g ⟨x,r,e⟩

theorem below_label (d : c ≤ a) (v : ∀ x ∈ f.labels, G.Beyond c x) (l : p ≤ (G.proj c)) :
    ∃ y ≤ c, G.proj y ≤ p ∧ ∃ x ∈ f.labels, y ≤ x := by
  obtain ⟨x,m,q,e,g⟩ := f.pred p (l.trans (G.mono d))
  have k := e.trans l
  obtain ⟨y,t,w⟩ := G.lift c q k
  exact ⟨y,t,w.trans e,x,m,(v x m ⟨q,k,g⟩).2 y t (w.trans g)⟩

theorem confirm (one : Unique F) (meets : f.Meets (Settled F))
    (v : ∀ x ∈ f.labels, G.Beyond c x) (l : c ≤ a) (k : d ≤ c)
    {j : J} (m : F j d) (b : p ≤ (G.proj d)) : ∃ q ≤ p, f.reports F j q := by
  obtain ⟨s,g,e,x,u,t⟩ := below_label (k.trans l) (fun x w => (v x w).trans k) b
  have co : Compatible x d := ⟨_,t,g⟩
  rcases meets x u with ⟨i,y,z,r⟩|bad
  · obtain rfl := one i j y d r m ⟨_,t.trans z,g⟩
    exact ⟨_,e,x,u,G.mono t,y,z,r⟩
  exact False.elim (bad j d co m)

end Ranked
end Continuum.Preparation.Batch
end
