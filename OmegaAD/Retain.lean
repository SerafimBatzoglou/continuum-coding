import OmegaAD.Prune

/-! Thinness, both directions of projection, and finite avoidance
uniformly below one auxiliary condition. -/
noncomputable section
namespace OmegaAD.Spec.Sample
open Continuum Cardinal OmegaAD.Selection OmegaAD.Tree Set
variable {R : Type} [Preorder R] {T : Ground} {r s : R} {a b : I}
    (D : Sample T R)

def family (b : I) (r : R) (a : I) : Set (Req ℕ) :=
  {H | b ≤ a ∧ ∃ s ≤ r, D.Stable a s ∧ D.seen a s = H}

theorem small (cc : ChainCondition ℵ₁ R) (b : I) (r : R) (a : I) :
    (D.family b r a).Countable := by
  suffices #(D.family b r a) < ℵ₁ from
    countable_coe_iff.mp (mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp this))
  choose f _ h e using fun H : D.family b r a => H.property.2
  by_contra! big
  obtain ⟨i,j,n,y,u,v⟩ := cc.many f big
  exact n (Subtype.ext ((e i).symm.trans (((D.exact_level (h i) u).symm.trans
    (D.exact_level (h j) v)).trans (e j))))

theorem coherent (j : Joint R) (c : I) (r : R) (l : c ≤ a) (k : a ≤ b) :
    (fun H => Word.map (T.anc a b) '' H) '' D.family c r b = D.family c r a := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨_,s,m,h,rfl⟩,rfl⟩
    obtain ⟨t,g,u⟩ := D.decide j a s
    exact ⟨l,t,g.trans m,u,by rw [← D.exact_level h g]; exact (D.projects u (D.stable_down h g) k).symm⟩
  · rintro _ ⟨_,s,m,h,rfl⟩
    obtain ⟨t,g,u⟩ := D.decide j b s
    exact ⟨D.seen b t,⟨l.trans k,t,g.trans m,u,rfl⟩,
      (D.projects (D.stable_down h g) u k).trans (D.exact_level h g)⟩

def Disperses (b : I) (r : R) :=
  ∀ a H, H ∈ D.family b r a → Dispersed H

theorem disperse (h : Aux T R) {n : ℕ} (dim : ∀ i, (D.word i).n = n)
    (high : ∀ a, ∃ i, a < D.level i) (μ : I) :
    ∃ b > μ, ∃ r, D.Disperses b r := by
  obtain ⟨p,w⟩ := cluster h.cc high D.side
  obtain ⟨B⟩ := maximal_exists w
  let Y := Fin n
  let v (i : D.X) (j : Y) : Node :=
    (D.level i,(D.word i).node (Fin.cast (dim i).symm j))
  obtain ⟨r,k,c,g⟩ := B.avoid_large h.sparse v
  refine ⟨inc (max μ c),(le_max_left ..).trans_lt (inc_higher _),r,?_⟩
  rintro a _ ⟨l,s,m,⟨d,e⟩,rfl⟩ F u
  have ca := (le_max_right μ c).trans_lt (inc_le.mp l)
  let _ := u.fintype
  let f (z : F × Y) (i : D.X) := edge (T.name R) (a,z.1.val) (v i z.2)
  obtain ⟨i,hi,t,x,y,z⟩ := B.late f (m.trans k)
    (fun j _ h' => g a ca _ j.2 _ (h'.trans m)) (max a d)
  refine ⟨_,e i (max_lt_iff.mp hi).2 ⟨t,x,y⟩,?_⟩
  intro j hj
  let h' : F := ⟨(D.cut a i).node j,hj⟩
  apply z (h',Fin.cast (dim i) j) t le_rfl
  change T.below a (T.anc a (D.level i) ((D.word i).node j)) (D.level i)
    ((D.word i).node (Fin.cast (dim i).symm (Fin.cast (dim i) j)))
  exact T.pred_below (max_lt_iff.mp hi).1 (D.legal i j)

end OmegaAD.Spec.Sample
