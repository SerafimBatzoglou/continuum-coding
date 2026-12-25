module

public import Continuum.Reductions

/-! # Absoluteness of the low-edge bound between Boolean completions -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

variable {S : Type} [Preorder S]

namespace Map
variable (F : Map S P) {p : P} {i : Mu}

def transport {r : ℕ → Value S} (s : S) (red : Reduces F p s)
    (a : Bits.Enumeration (bits (F ∘ r)) (Projection.id _) p i) :
    Bits.Enumeration (bits r) (down F) (⟨(p,s),red⟩ : Support F) i where
  value x n u := a.value x n u.val.1
  stable x n u v h := a.stable _ _ _ _ h.1
  total u up x := by
    obtain ⟨q,qu,h⟩ := restrict F u
    obtain ⟨t,tq,n,g⟩ := a.total _ (qu.trans up.1) x
    obtain ⟨v,vu,e⟩ := refine_reduction F u (tq.trans qu) (Value.down _ tq h)
    exact ⟨v,vu,n,by rw [e]; exact g⟩
  inside u up x n h := u.property _ (a.inside _ up.1 x n h)
  onto u up n h := by
    obtain ⟨q,qu,hq⟩ := restrict F u
    have le : cone u.val.2 ≤ r (2*n) := le_cone.mpr h
    have hit := OrderHomClass.mono F le q hq
    obtain ⟨t,tq,x,g⟩ := a.onto _ (qu.trans up.1) n hit
    obtain ⟨v,vu,e⟩ := refine_reduction F u (tq.trans qu) (Value.down _ tq hq)
    exact ⟨v,vu,x,by rw [e]; exact g⟩
  order u up x y m n hx hy := by
    constructor
    · intro h
      obtain ⟨q,qu,g⟩ := realize F u.property (b := r _) h
      exact (a.order _ (qu.trans up.1) _ _ _ _ (a.stable _ _ _ _ qu hx)
        (a.stable _ _ _ _ qu hy)).mp g
    · intro lt
      exact u.property _ ((a.order _ up.1 x y m n hx hy).mpr lt)

theorem downstairs {r : ℕ → Value S} (code : CodesAt (F ∘ r) i p) :
    ∃ s, Nonempty (Bits.Enumeration (bits r) (Projection.id _) s i) := by
  obtain ⟨s,red⟩ := reduction F p
  obtain ⟨e⟩ := enumerates code
  exact ⟨s,⟨(transport F s red e).descend (fun _ _ => Value.regular _)⟩⟩

def real (x : Real S) : Real P := fun m k => F (x m k)

theorem columns_eq (x y z : Real S) :
    columns (real F x) (real F y) (real F z) = F ∘ columns x y z := by
  funext m
  simp only [columns,real,Function.comp_apply,map_iInf,map_iSup,map_inf]

theorem low_edge {I : Type} {β : Mu} {x : I → Real S} {a b w : I}
    (h : Exclusion.LowAt (pack ∘ x) β a b w) (p : P) :
    (low (columns (real F (x a)) (real F (x b)) (real F (x w))) β).atCond p := by
  intro q _ g
  obtain ⟨u,_,j,le,code⟩ := g q le_rfl
  rw [columns_eq] at code
  obtain ⟨t,e⟩ := downstairs F code
  rw [packed] at e
  exact le.not_gt (h t j e.some)

end Map

end Continuum.BooleanTest
end
