module

public import Continuum.LevelMaps

/-! # Boolean readings from a projection defined on a dense family -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set

structure DenseProjection (P S : Type) [Preorder P] [Preorder S] where
  graph : P → S → Prop
  total : ∀ p, ∃ q ≤ p, ∃ s, graph q s
  mono : ∀ {q p t s}, graph q t → graph p s → q ≤ p → t ≤ s
  lift : ∀ {p s}, graph p s → ∀ t ≤ s, ∃ q ≤ p, ∃ u ≤ t, graph q u

namespace DenseProjection
variable {P S : Type} [Preorder P] [Preorder S] (d : DenseProjection P S)

def read (b : Value S) : Value P :=
  close (fun p => ∃ s, d.graph p s ∧ b.atCond s)

theorem test {p s} (h : d.graph p s) (b : Value S) :
    (d.read b).atCond p ↔ b.atCond s := by
  constructor
  · intro e
    apply b.regular
    intro t ts
    obtain ⟨q,qp,u,ut,g⟩ := d.lift h t ts
    obtain ⟨r,rq,v,f,bv⟩ := e q qp
    exact ⟨v,(d.mono f g rq).trans ut,bv⟩
  · intro e q qp
    obtain ⟨r,rq,t,g⟩ := d.total q
    exact ⟨r,rq,t,g,b.down (d.mono g h (rq.trans qp)) e⟩

theorem determine {a b : Value P}
    (eq : ∀ p s, d.graph p s → (a.atCond p ↔ b.atCond p)) : a = b := by
  apply Value.ext
  intro p
  constructor
  · intro h
    apply b.regular
    intro q le
    obtain ⟨r,rq,s,g⟩ := d.total q
    exact ⟨r,rq,(eq r s g).mp (a.down (rq.trans le) h)⟩
  · intro h
    apply a.regular
    intro q le
    obtain ⟨r,rq,s,g⟩ := d.total q
    exact ⟨r,rq,(eq r s g).mpr (b.down (rq.trans le) h)⟩

def hom : Map S P where
  toFun := d.read
  map_sInf' A := by
    apply d.determine
    intro p s g
    rw [d.test g]
    change (∀ b ∈ A, Value.atCond b s) ↔ ∀ a ∈ d.read '' A, Value.atCond a p
    simp only [forall_mem_image,d.test g]
  map_sSup' A := by
    apply d.determine
    intro p s g
    rw [d.test g]
    change dense s (fun t => ∃ b ∈ A, Value.atCond b t) ↔
      dense p (fun r => ∃ a ∈ d.read '' A, Value.atCond a r)
    constructor
    · intro h q qp
      obtain ⟨r,rq,t,f⟩ := d.total q
      obtain ⟨u,ut,b,hb,v⟩ := h t (d.mono f g (rq.trans qp))
      obtain ⟨w,wr,x,xu,e⟩ := d.lift f _ ut
      exact ⟨w,wr.trans rq,d.read b,mem_image_of_mem _ hb,(d.test e b).mpr (b.down xu v)⟩
    · intro h t ts
      obtain ⟨q,qp,u,ut,f⟩ := d.lift g _ ts
      obtain ⟨r,rq,_,⟨b,hb,rfl⟩,v⟩ := h q qp
      obtain ⟨w,wr,x,e⟩ := d.total r
      exact ⟨x,(d.mono e f (wr.trans rq)).trans ut,b,hb,
        (d.test e _).mp (Value.down _ wr v)⟩

theorem faithful (onto : ∀ s, ∃ p t, t ≤ s ∧ d.graph p t) :
    Function.Injective d.hom := by
  have reflect (a b : Value S) (eq : d.hom a = d.hom b) : a ≤ b := by
    intro s h
    apply b.regular
    intro t ts
    obtain ⟨p,u,ut,g⟩ := onto t
    have v : (d.hom a).atCond p := (d.test g _).mpr (a.down (ut.trans ts) h)
    rw [eq] at v
    exact ⟨u,ut,(d.test g _).mp v⟩
  exact fun a b e => le_antisymm (reflect a b e) (reflect b a e.symm)

/-- If projecting a dense condition below a forces membership in its cone
even for every stronger projected value, the cone is in the range. -/
theorem cone_range (a : P)
    (reflect : ∀ {p q s t}, d.graph p s → d.graph q t → t ≤ s → p ≤ a → q ≤ a) :
    ∃ b, d.hom b = cone a := by
  let A := {s | ∃ p ≤ a, d.graph p s}
  refine ⟨⨆ s : A, cone s.val,?_⟩
  apply le_antisymm
  · rw [map_iSup]
    apply iSup_le
    intro s
    obtain ⟨p,pa,g⟩ := s.property
    intro r hr q qr
    obtain ⟨u,uq,t,f⟩ := d.total q
    have b := (d.test f (cone s.val)).mp (Value.down _ (uq.trans qr) hr)
    obtain ⟨x,xt,xs⟩ := b t le_rfl
    obtain ⟨v,vu,y,yx,e⟩ := d.lift f x xt
    exact ⟨v,vu.trans uq,reflect g e (yx.trans xs) pa⟩
  · apply le_cone.mpr
    intro q qa
    obtain ⟨p,pq,s,g⟩ := d.total q
    exact ⟨p,pq,s,g,le_cone.mp (le_iSup (fun s : A => cone s.val) ⟨s,p,pq.trans qa,g⟩)⟩

end DenseProjection
end Continuum.BooleanTest
end
