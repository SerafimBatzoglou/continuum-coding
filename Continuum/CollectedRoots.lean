import Continuum.BarrierRows

/-! # Finding a small common root over an adjusted universe -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

namespace Pools

def Seen (H : Index θ → Bounds τ ρ V p) (v : V) (i : Index θ) (q : P) :=
  ∃ j : (H i).row.dom, q ≤ j.val ∧ v ∈ ((H i).data j).2

theorem early (a : Pools P θ τ ρ) (U : Set V) (sz : #U < θ)
    (H : Index θ → Bounds τ ρ V p) (q : P) :
    ∃ r ≤ q, ∃ i : Index θ, ∀ v ∈ U, ∀ t ≤ r, Seen H v i t →
      ∃ j < i, ∃ w : (H j).row.dom, Compatible w.val t ∧ v ∈ ((H j).data w).2 := by
  let F (v : U) i r := Seen H v.val i r ∨ ∀ t ≤ r, ∀ j, ¬ Seen H v.val j t
  obtain ⟨r,l,S,h,e⟩ := Grove.Bounded.dense a.bounded (p := q) sz (F := F) (by
    intro v z _
    by_cases g : ∃ t ≤ z, ∃ j, Seen H v.val j t
    · obtain ⟨t,k,j,m⟩ := g
      exact ⟨t,k,j,Or.inl m⟩
    obtain ⟨i⟩ := Index.nonempty a.reg.aleph0_le
    exact ⟨z,le_rfl,i,Or.inr (fun t k j m => g ⟨t,k,j,m⟩)⟩) (by
      rintro v i z t d (⟨j,k,m⟩|g)
      · exact Or.inl ⟨j,d.trans k,m⟩
      exact Or.inr (fun _ l => g _ (l.trans d)))
  obtain ⟨i,b⟩ := Grove.stage_bound a.reg h Subtype.val
  refine ⟨r,l,i,?_⟩
  intro v m t d g
  obtain ⟨z,k,j,n,f⟩ := e ⟨v,m⟩ t d
  rcases f with ⟨w,y,u⟩|bad
  · exact ⟨j,b ⟨j,n⟩,w,⟨z,y,k⟩,u⟩
  obtain ⟨w,y,u⟩ := g
  exact False.elim (bad z le_rfl i ⟨w,k.trans y,u⟩)

theorem root_search (a : Pools P θ τ ρ) (h : Abundant idx W p)
    (small : ∀ x, #(s x) < θ) (down : ∀ x q z, z ≤ q → W x q → W x z) :
    ∃ q ≤ p, ∃ r : Set V, #r < θ ∧ Room τ s idx W r q := by
  by_contra! no
  choose step ok using fun i : Index θ => fun H : Iio i → Bounds τ ρ V p =>
    a.next ((Index.small i).le.trans a.le) H down no
  let F := wellFounded_lt.fix (C := fun _ : Index θ => Bounds τ ρ V p)
    (fun i g => step i (fun j => g j.val j.property))
  have eq (i) : F i = step i (fun j => F j.val) := WellFounded.fix_eq _ _ _
  have stops (i) : Stops s idx W θ (fun j : Iio i => F j.val) (F i) := by
    rw [eq i]; exact ok _ _
  obtain ⟨q,d,b,_,_,g⟩ := a.capture_rows ((mk_ord_toType _).le.trans a.le)
    (fun i => (F i).row) (fun i j => ((F i).data j).2) (fun i => (F i).small)
    (fun i j => ((F i).data j).1) p
  obtain ⟨r,k,x,y,m⟩ := h q d b
  obtain ⟨t,l,i,w⟩ := a.early (s x) (small x) F r
  obtain ⟨z,e,u,f,v⟩ := (F i).row.pred t ((l.trans k).trans d)
  let j : (F i).row.dom := ⟨z,e⟩
  obtain ⟨S,sub,block⟩ := stops i j
  let R : Delta.Roots θ S :=
    ⟨s x ∩ S,inter_subset_right,(mk_le_mk_of_subset inter_subset_left).trans_lt (small x)⟩
  have le := (g i j ⟨u,v,f.trans (l.trans k)⟩).1.le.trans m
  apply block R u v x (down x r u (f.trans l) y) le inter_subset_left
  rintro o ⟨ox,oz⟩
  obtain ⟨j',lt,n,⟨b',k',l'⟩,t'⟩ := w o ox u f ⟨j,v,oz⟩
  exact ⟨ox,sub ⟨j',lt⟩ n ⟨b',k',l'.trans v⟩ t'⟩

end Pools
end Continuum.Preparation.Batch
end
