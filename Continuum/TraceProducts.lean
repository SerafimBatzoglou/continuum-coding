import Continuum.SupportTraces

/-! # Lifting the higher product chain condition through the lower table and forest -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

variable {R : Type} [Preorder R] {π : Projection R P} {β : Cardinal.{0}}

namespace Traces
open Grove (Node Levels ProductCC Overlap moveTree ReadLists agree_iff)

theorem empty_cc (reg : RegularHeight ρ) (L : Empty → Levels P θ ρ) : ProductCC L := by
  intro u _ _ p _
  obtain ⟨i⟩ := Index.nonempty reg.unct.le
  have := reg.no_max
  obtain ⟨j,g⟩ := exists_gt i
  exact ⟨p,le_rfl,i,j,g,fun b => b.val.elim⟩

theorem quotient (t : Traces π θ τ V) (s : Pools P θ τ ρ) : π.QuotientCC ρ := by
  intro p X act conflict
  by_contra! bad
  let T := Index ρ × R × t.good
  let W (x : T) q := q ≤ π.proj x.2.2.val ∧ x.2.2.val ≤ x.2.1 ∧ (X x.1 x.2.1).atCond q
  have many : Abundant Prod.fst W p := by
    intro q l b
    obtain ⟨r,k,i,x,h,m⟩ := bad q l b
    obtain ⟨z,d,v⟩ := act r (k.trans l) i x h _ le_rfl
    obtain ⟨y,e,o⟩ := π.lift x z v
    obtain ⟨w,a,g⟩ := t.dense y
    have le := (π.mono a).trans (o.trans d)
    exact ⟨_,le.trans k,(i,x,⟨w,g⟩),⟨le_rfl,a.trans e,Value.down _ le h⟩,m⟩
  have cc := empty_cc (θ := θ) (P := P) s.high Empty.elim
  obtain ⟨z,x,y,f,d,e,g,zx,zy,_⟩ := t.pair s (fun x => x.2.2) many
    (fun _ _ _ l v => ⟨l.trans v.1,v.2.1,Value.down _ l v.2.2⟩) (fun _ _ e => e.1)
    cc ∅ (by simpa using (aleph0_pos.trans_le s.reg.aleph0_le))
    (fun _ i => i.val.elim) (fun _ _ _ i => i.val.elim)
  exact conflict _ d _ _ f.ne _ _ e.2.2 g.2.2 z (zx.trans e.2.1)
    (zy.trans g.2.1) (le_cone.mp le_rfl)

theorem products (t : Traces π θ τ V) (s : Pools P θ τ ρ)
    {L : I → Levels P θ ρ} (cc : ProductCC L) (rd : ReadLists θ π) :
    ProductCC (fun b => moveTree π (L b)) := by
  intro u sz X a tot
  let T := Index ρ × t.good × (u → Node θ ρ → Value P)
  let W (x : T) q := q ≤ π.proj x.2.1.val ∧ x.2.1.val ≤ a ∧
    (∀ b, (⨆ v, x.2.2 b v).atCond (π.proj x.2.1.val)) ∧
    ∀ b v y, y ≤ x.2.1.val → (x.2.2 b v).atCond (π.proj y) → (X x.1 b v).atCond y
  have many : Abundant Prod.fst W (π.proj a) := by
    intro q l j
    obtain ⟨b,k,e⟩ := π.lift _ _ l
    obtain ⟨z,d,N,h,g⟩ := rd sz (X j) b (fun i => Value.down _ k (tot j i))
    obtain ⟨y,c,o⟩ := t.dense z
    exact ⟨_,(π.mono (c.trans d)).trans e,(j,⟨y,o⟩,N),
      ⟨le_rfl,c.trans (d.trans k),fun i => Value.down _ (π.mono c) (h i),
       fun i v y l => g i v y (l.trans c)⟩,le_rfl⟩
  obtain ⟨z,x,y,f,_,m,n,zx,zy,w⟩ := t.pair s (fun x => x.2.1) many
    (fun _ _ _ l e => ⟨l.trans e.1,e.2⟩) (fun _ _ e => e.1) cc u sz (fun x => x.2.2)
    (fun _ _ e b => Value.down _ e.1 (e.2.2.1 b))
  refine ⟨z,zx.trans m.2.1,x.1,y.1,f,?_⟩
  intro b r l
  obtain ⟨q,k,v,o,hx,hy,e⟩ := w b _ (π.mono l)
  obtain ⟨d,h,u⟩ := π.lift _ _ k
  exact ⟨d,h,v,o,m.2.2.2 b v d (h.trans (l.trans zx)) (Value.down _ u hx),
    n.2.2.2 b o d (h.trans (l.trans zy)) (Value.down _ u hy),agree_iff.mpr (e.down u)⟩

end Traces
end Continuum.Preparation.Batch
end
