import Continuum.SpareBranches

/-! # The generic branch and exact reading at every selected coordinate -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

namespace PickOrder
open Stem
variable {x : PickOrder θ π Z C} {j : I}

theorem tall (t : TreesAt A Z) (a : (C j).atCond x.first) (h : Points i) :
    ∃ y ≤ x, ∃ m : j ∈ y.supp, h ≤ (y.node ⟨j,m⟩).ht := by
  let p := π.proj x.first
  have step : ∃ q ≤ p, ∃ b : Stem (base i), (Z j b).atCond q ∧ h ≤ b.ht ∧
      ∀ m, b ≤ x.node ⟨j,m⟩ := by
    by_cases c : j ∈ x.supp
    · let s := x.node ⟨j,c⟩
      obtain ⟨q,l,d,r,g⟩ := t.initial p j (max h s.ht)
      have m := (g _ le_rfl s (le_max_right _ _)).mp
        (Value.down _ l (x.valid ⟨j,c⟩))
      obtain ⟨b,v,e,k⟩ := Approx.extend m (le_max_right _ _) r
      exact ⟨q,l,b,(g _ le_rfl b e.le).mpr v,(le_max_left _ _).trans_eq e.symm,fun _ => k⟩
    obtain ⟨q,l,d,r,g⟩ := t.initial p j h
    obtain ⟨w,v⟩ := d.inhabited
    exact ⟨q,l,cut w h,(g _ le_rfl (cut w h) le_rfl).mpr (Approx.project v r),
      le_rfl,fun m => (c m).elim⟩
  obtain ⟨q,l,b,m,e,k⟩ := step
  obtain ⟨r,v,d⟩ := π.lift x.first q l
  let y : PickOrder θ π Z C := {
    first := r
    supp := {j}
    small := by rw [mk_singleton]; exact one_lt_aleph0.trans_le A.reg.aleph0_le
    node := fun _ => b
    active := by rintro ⟨u,hu⟩; obtain rfl : u = j := hu; exact Value.down _ v a
    valid := by rintro ⟨u,hu⟩; obtain rfl : u = j := hu; exact Value.down _ d m }
  obtain ⟨z,zx,zy,_⟩ := merge (x := x) (y := y) A.reg.aleph0_le v le_rfl (by
    intro u g f
    obtain rfl : u = j := f
    exact ⟨b,Value.down _ d m,k g,le_rfl⟩)
  obtain ⟨n,o⟩ := zy.2 j rfl
  exact ⟨z,zx,n,e.trans o.1⟩

def mark (j : I) (s : Stem (base i)) (x : PickOrder θ π Z C) :=
  ∃ m : j ∈ x.supp, x.node ⟨j,m⟩ ≤ s

theorem mark_down {s : Stem (base i)} {y : PickOrder θ π Z C} (m : mark j s x) (l : y ≤ x) :
    mark j s y := by
  obtain ⟨h,g⟩ := m
  obtain ⟨k,v⟩ := l.2 _ h
  exact ⟨k,v.trans g⟩

theorem fit {s t : Stem (base i)} (a : mark j s x) (b : mark j t x) : Compatible s t :=
  ⟨_,a.choose_spec,b.choose_spec⟩

theorem marked (t : TreesAt A Z) {s : Stem (base i)} (h : mark j s x) :
    (pull prior (Z j s)).atCond x := (t.displayed j).down h.choose_spec _ (x.valid ⟨_,h.choose⟩)

def branch (t : TreesAt A Z) (a : (C j).atCond x.first) :
    Through (relation A (pullTrees prior Z j)) x where
  D h v y := y ≤ x ∧ ∃ s, mark j s y ∧ s.ht = h ∧ A.code s = v
  below h := h.1
  dense h y l := by
    obtain ⟨z,k,m,d⟩ := tall (x := y) t (Value.down _ l.1 a) h
    exact ⟨z,k,_,k.trans l,cut (z.node ⟨_,m⟩).bits h,⟨m,d,rfl⟩,rfl,rfl⟩
  level := by
    rintro _ _ _ ⟨_,s,m,rfl,rfl⟩
    exact (level_at A).mpr ⟨_,marked t m,rfl,rfl⟩
  unique := by
    rintro _ _ _ _ _ ⟨_,s,m,rfl,rfl⟩ ⟨_,v,n,e,rfl⟩ ⟨z,u,w⟩
    exact congrArg A.code (same (fit (mark_down m u) (mark_down n w)) e.symm)
  coherent := by
    rintro _ _ _ _ _ _ l ⟨_,s,m,rfl,rfl⟩ ⟨_,v,n,rfl,rfl⟩ z u w
    have a := mark_down m u
    have b := mark_down n w
    obtain ⟨_,c,d⟩ := fit a b
    exact (pred_at A).mpr ⟨_,_,marked t a,marked t b,rfl,rfl,l,c.2.compare d.2 l.le⟩

theorem exact {V : Type} (t : TreesAt A Z) (cl : ShortClosed (base i) P)
    (T : TraceRule θ π V) (C : I → Value R) (j : I) :
    pathValue (relation A (pullTrees (prior (θ := θ) (π := π) (Z := Z) (C := C)) Z j)) =
      pull previous (C j) := by
  apply Value.ext
  intro x
  constructor
  · intro m
    apply Value.regular
    intro y l
    by_contra! bad
    obtain ⟨z,k,⟨b⟩⟩ := m y l
    have no : (C j)ᶜ.atCond z.first := by
      intro r h u
      exact bad (z.move r h) ((z.move_le _ h).trans k) u
    exact no_path ((t.displayed j).lift prior) (unused t cl T z j no) b
  · intro a y l
    exact ⟨y,le_rfl,⟨branch t (j := j) (Value.down _ l.1 a)⟩⟩

end PickOrder

end Continuum.Preparation
end
