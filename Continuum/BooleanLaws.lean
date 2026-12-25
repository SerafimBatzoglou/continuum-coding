module

public import Continuum.Boolean

/-! # Reading Boolean values at a condition -/

@[expose] public section
namespace Continuum.Value
open SmallName

universe u
variable {P : Type} [Preorder P] {I : Sort u}

theorem inf_at (x y : Value P) (p : P) :
    (x ⊓ y).atCond p ↔ x.atCond p ∧ y.atCond p := Iff.rfl

theorem all_at (x : I → Value P) (p : P) :
    (⨅ i, x i).atCond p ↔ ∀ i, (x i).atCond p := by
  change (∀ y ∈ Set.range x, Value.atCond y p) ↔ _
  exact Set.forall_mem_range

theorem some_at (x : I → Value P) (p : P) :
    (⨆ i, x i).atCond p ↔ dense p (fun q => ∃ i, (x i).atCond q) := by
  change dense p (fun q => ∃ y ∈ Set.range x, Value.atCond y q) ↔ _
  simp only [Set.exists_range_iff]

def cone (a : P) := close (· ≤ a)

theorem le_cone {x : Value P} {a : P} : cone a ≤ x ↔ x.atCond a := by
  constructor
  · exact fun h => h a fun q le => ⟨q,le_rfl,le⟩
  · exact fun h p g => x.regular fun q l => (g q l).imp fun _ t => ⟨t.1,x.down t.2 h⟩

theorem imp_at (x y : Value P) (p : P) :
    (xᶜ ⊔ y).atCond p ↔ ∀ q ≤ p, x.atCond q → y.atCond q := by
  constructor
  · intro h q l xq
    apply y.regular
    intro r rq
    obtain ⟨s,sr,g⟩ := h r (rq.trans l)
    exact ⟨s,sr,g.resolve_left fun no => no s le_rfl (x.down (sr.trans rq) xq)⟩
  · intro g q l
    obtain ⟨r,rq,t⟩ := casesAt x q
    exact ⟨r,rq,t.symm.imp_right (g r (rq.trans l))⟩

theorem joint_at (x : Value P) (p a : P) :
    ((cone a)ᶜ ⊔ x).atCond p ↔ joint p a x.atCond := by
  rw [imp_at]
  constructor
  · exact fun h q qp qa => h q qp fun r rq => ⟨r,le_rfl,rq.trans qa⟩
  · intro h q qp g
    exact x.regular fun r rq =>
      (g r rq).imp fun _ t => ⟨t.1,h _ (t.1.trans (rq.trans qp)) t.2⟩

theorem exists_at (a : I → P) (x : I → Value P) (p : P) :
    (⨆ i, cone (a i) ⊓ x i).atCond p ↔
      dense p (fun q => ∃ i, q ≤ a i ∧ (x i).atCond q) := by
  rw [some_at]
  constructor
  · intro h q l
    obtain ⟨r,rq,i,g,b⟩ := h q l
    obtain ⟨s,sr,si⟩ := g r le_rfl
    exact ⟨s,sr.trans rq,i,si,(x i).down sr b⟩
  · intro h q l
    obtain ⟨r,rq,i,ri,b⟩ := h q l
    exact ⟨r,rq,i,fun s sr => ⟨s,le_rfl,sr.trans ri⟩,b⟩

end Continuum.Value
