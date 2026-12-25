import Continuum.RankedProjection

/-! # Local collection for antichains of tree, table and product labels -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
variable {P R : Type} [Preorder P] [Preorder R] {κ τ : Cardinal.{0}} {I : Type}
    {p q : P} {a c d : R} {U : Set R}

namespace Ranked
variable {G : Ranked R P κ}

structure Front (G : Ranked R P κ) (a : R) where
  labels : Set R
  below : ∀ c ∈ labels, c ≤ a ∧ (G.rank a) < (G.rank c)
  unique : ∀ c ∈ labels, ∀ d ∈ labels, Compatible (G.proj c) (G.proj d) → c = d
  pred : ∀ p ≤ (G.proj a), ∃ c ∈ labels, Compatible p (G.proj c)

def Front.Follows (f g : Front G a) := ∀ c ∈ f.labels, ∀ d ∈ g.labels, G.Beyond c d

def Front.Meets (f : Front G a) (W : R → Prop) := ∀ c ∈ f.labels, W c

def Chain [LinearOrder I] (H : I → Front G a) := ∀ i j, i < j → (H j).Follows (H i)

theorem Chain.coherent [LinearOrder I] {H : I → Front G a} (ok : Chain H)
    (sub : ∀ c ∈ U, c = a ∨ ∃ i, c ∈ (H i).labels) : G.Coherent U := by
  intro c m d n t q l k
  rcases sub c m with rfl|⟨i,f⟩
  · rcases sub d n with rfl|⟨j,g⟩
    · exact l
    exact l.trans ((H j).below d g).1
  rcases sub d n with rfl|⟨j,g⟩
  · exact False.elim (((H i).below c f).2.not_ge t)
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact (ok i j lt d g c f ⟨_,G.mono l,k⟩).2 q l k
  · obtain rfl := (H i).unique c f d g ⟨_,k,G.mono l⟩
    exact l
  exact False.elim ((ok j i lt c f d g ⟨_,k,G.mono l⟩).1.not_ge t)

theorem collect_fronts (coll : CollectsAt τ P) (inf : ℵ₀ ≤ τ) (succ : κ = Order.succ τ)
    (H : I → Front G a) (small : #I < κ) (p : P) :
    ∃ q ≤ p, ∃ U : Set R, #U < κ ∧ a ∈ U ∧
      (∀ c ∈ U, c = a ∨ ∃ i, c ∈ (H i).labels) ∧
      ∀ i c, c ∈ (H i).labels → Compatible q (G.proj c) → c ∈ U := by
  let S (i : I) := {r | ∃ c ∈ (H i).labels, r ≤ (G.proj c)}
  have le := Order.lt_succ_iff.mp (small.trans_eq succ)
  obtain ⟨q,l,T,sub,sz,g⟩ := coll.select inf le S p
  let J := Σ i, ↥(T i)
  choose f v b using fun j : J => show ∃ c ∈ (H j.1).labels, j.2.val ≤ (G.proj c)
    from sub j.1 j.2.property
  have small' : #↥(insert a (range f)) < κ := by
    rw [← singleton_union]
    apply (mk_union_le _ _).trans_lt
    apply add_lt_of_lt (inf.trans ((Order.le_succ _).trans_eq succ.symm))
    · exact mk_lt_aleph0.trans (inf.trans_lt ((Order.lt_succ _).trans_eq succ.symm))
    exact (mk_range_le.trans sz).trans_lt ((Order.lt_succ _).trans_eq succ.symm)
  refine ⟨q,l,_,small',mem_insert _ _,?_,?_⟩
  · rintro c (rfl|⟨j,rfl⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨_,v j⟩
  rintro i c m ⟨r,d,e⟩
  obtain ⟨u,w,t,y,z⟩ := g i r d ⟨c,m,e⟩
  let j : J := ⟨i,u,w⟩
  have eq := (H i).unique _ (v j) c m ⟨t,z.trans (b j),y.trans e⟩
  exact Or.inr ⟨j,eq⟩

end Ranked
end Continuum.Preparation.Batch
end
