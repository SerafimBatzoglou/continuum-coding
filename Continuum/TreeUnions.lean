module

public import Continuum.BranchSelection

/-! # Interpreting the simultaneous tree forcing

A directed family meeting the height requirements determines the trees
on all levels. For the product argument the list of distinct indices
itself may be new and the antichain entries may depend on that list.
-/

@[expose] public section
noncomputable section
namespace Continuum.Sealing.J
open Cardinal Set Value

variable {θ ρ : Cardinal.{0}} {I K H : Type} {A : Arithmetic θ ρ}

def Meets (p : H → J A I) :=
  ∀ i h, ∃ k, h ≤ ((p k).val i).height

def unionTree (p : H → J A I) (dir : Directed (· ≥ ·) p) (tall : Meets p)
    (i : I) : Realization A where
  nodes := ⋃ k, ((p k).val i).body
  initial h := by
    obtain ⟨k,l⟩ := tall i h
    refine ⟨_,l,fun s b => ⟨?_,fun m => mem_iUnion.mpr ⟨k,m⟩⟩⟩
    intro m
    obtain ⟨j,w⟩ := mem_iUnion.mp m
    obtain ⟨t,u,v⟩ := dir j k
    exact ((v i).2 _ (b.trans l)).mp (Approx.keeps (u i) w)

theorem in_union {p : H → J A I} (dir : Directed (· ≥ ·) p) (tall : Meets p)
    {i : I} {s : Stem ρ} :
    s ∈ (unionTree p dir tall i).nodes ↔ ∃ k, (tree A i s).atCond (p k) := by
  constructor
  · intro m
    obtain ⟨k,w⟩ := mem_iUnion.mp m
    exact ⟨k,member w⟩
  · rintro ⟨k,w⟩
    obtain ⟨j,h⟩ := tall i s.ht
    obtain ⟨t,u,v⟩ := dir k j
    exact mem_iUnion.mpr ⟨t,(decided (h.trans (v i).1)).mp (Value.down _ u w)⟩

/-- The index name is injective on the cone. Only the values of the
entry name at the indices actually chosen must be valid nodes. -/
theorem named_product {p : J A I} (small : #K < θ)
    (f : K → I → Value (J A I)) (list : ∀ k, (⨆ i, f k i).atCond p)
    (inj : ∀ q ≤ p, ∀ k l i, (f k i).atCond q → (f l i).atCond q → k = l)
    (X : Index ρ → K → Stem ρ → Value (J A I))
    (total : ∀ j k, (⨆ s, X j k s).atCond p)
    (valid : ∀ j k i s q, q ≤ p → (f k i).atCond q → (X j k s).atCond q →
      (tree A i s).atCond q) :
    ∃ q ≤ p, ∃ g : K ↪ I, ∃ j l, j ≠ l ∧ ∃ x y z : K → Stem ρ, z ≤ x ∧ z ≤ y ∧
      ∀ k, (f k (g k)).atCond q ∧ (X j k (x k)).atCond q ∧
        (X l k (y k)).atCond q ∧ (tree A (g k) (z k)).atCond q := by
  obtain ⟨r,le,g,hg⟩ := decide_all (small.trans A.lt) f list
  have one : Function.Injective g := by
    rintro k l e
    exact inj r le k l _ (hg k) (e.symm ▸ hg l)
  let e := Equiv.ofInjective g one
  have eq (i : range g) : g (e.symm i) = i.val :=
    congrArg Subtype.val (e.apply_symm_apply i)
  have sz : #(range g) < θ := mk_range_le.trans_lt small
  obtain ⟨q,k,j,l,n,x,y,z,u,v,w⟩ := full_cc (p := r) sz
    (fun j i => X j (e.symm i)) (fun j i => Value.down _ le (total _ _))
    (fun j i s q d m => valid j _ i.val s q (d.trans le)
      (Value.down _ d (eq i ▸ hg (e.symm i))) m)
  refine ⟨q,k.trans le,⟨g,one⟩,j,l,n,x ∘ e,y ∘ e,z ∘ e,
    fun i => u (e i),fun i => v (e i),fun i => ⟨Value.down _ k (hg i),?_⟩⟩
  have hit := w (e i)
  rw [e.symm_apply_apply] at hit
  exact hit

end Continuum.Sealing.J
end
