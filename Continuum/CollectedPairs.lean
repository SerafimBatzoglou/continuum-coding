import Continuum.CollectedRoots

/-! # Compatible pairs on a common support root with arbitrary node names -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

namespace Pools

theorem rows (a : Pools P θ τ ρ) (h : Room τ s idx W root p)
    (small : ∀ x, #(s x) < θ) :
    ∃ F : Index ρ → Pick s W root p, ∀ i j, i < j → Earlier idx (F i) (F j) := by
  have build (i : Index ρ) (H : Iio i → Pick s W root p) :
      ∃ z : Pick s W root p, ∀ j, Earlier idx (H j) z := by
    let F (r : P) (x : X) := W x r ∧ root ⊆ s x ∧
      ∀ j (t : (H j).row.dom), Compatible t.val r →
        idx ((H j).val t) < idx x ∧ s ((H j).val t) ∩ s x ⊆ root
    obtain ⟨D,v,g⟩ := row_select (p := p) F (by
      intro q l
      obtain ⟨r,k,b,U,z,f⟩ := a.capture_rows (a.reduce (Index.small i)) (fun j => (H j).row)
        (fun j t => s ((H j).val t)) (fun _ _ => (small _).le.trans a.le)
        (fun j t => idx ((H j).val t)) q
      obtain ⟨t,e,x,w,m,d,y⟩ := h r (k.trans l) b U z
      refine ⟨t,e.trans k,x,w,d,?_⟩
      rintro j c ⟨o,n,g⟩
      obtain ⟨u,v⟩ := f j c ⟨o,n,g.trans e⟩
      exact ⟨u.trans_le m,fun _ b => y ⟨b.2,v b.1⟩⟩)
    exact ⟨⟨D,v,fun t => (g t).1,fun t => (g t).2.1⟩,fun j t x => (g x).2.2 j t⟩
  choose step ok using build
  let F := wellFounded_lt.fix (C := fun _ : Index ρ => Pick s W root p)
    (fun i g => step i (fun j => g j.val j.property))
  have eq (j) : F j = step j (fun a => F a.val) := WellFounded.fix_eq _ _ _
  exact ⟨F,fun i j l => by rw [eq j]; exact ok j (fun a => F a.val) ⟨i,l⟩⟩

open Grove (Node Levels ProductCC Overlap)

theorem pair (a : Pools P θ τ ρ) (h : Room τ s idx W root p)
    (small : ∀ x, #(s x) < θ) (down : ∀ x q z, z ≤ q → W x q → W x z)
    {L : I → Levels P θ ρ} (cc : ProductCC L) (u : Set I) (sz : #u < θ)
    (N : X → u → Node θ ρ → Value P)
    (total : ∀ x q, W x q → root ⊆ s x → ∀ b, (⨆ v, N x b v).atCond q) :
    ∃ q ≤ p, ∃ x y, idx x < idx y ∧ W x q ∧ W y q ∧ root ⊆ s x ∧ root ⊆ s y ∧
      s x ∩ s y ⊆ root ∧ Overlap L (N x) (N y) q := by
  obtain ⟨F,hist⟩ := a.rows h small
  let M (i : Index ρ) (b : u) (v : Node θ ρ) := Value.close fun q =>
    ∃ t : (F i).row.dom, q ≤ t.val ∧ (N ((F i).val t) b v).atCond q
  have tot (i b) : (⨆ v, M i b v).atCond p := by
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,m,z,k,y⟩ := (F i).row.pred q l
    let t : (F i).row.dom := ⟨r,m⟩
    obtain ⟨w,d,v,g⟩ := (some_at ..).mp
      (total _ _ ((F i).ok t) ((F i).contains t) b) z y
    exact ⟨w,d.trans k,v,fun _ l => ⟨_,le_rfl,t,l.trans (d.trans y),Value.down _ l g⟩⟩
  have read (i b v) (t : (F i).row.dom) (q) (l : q ≤ t.val) (m : (M i b v).atCond q) :
      (N ((F i).val t) b v).atCond q := by
    apply Value.regular
    intro r k
    obtain ⟨z,d,w,y,g⟩ := m r k
    have eq : w = t := Subtype.ext (by
      by_contra ne
      exact (F i).row.anti w.property t.property ne ⟨z,y,d.trans (k.trans l)⟩)
    subst w
    exact ⟨z,d,g⟩
  obtain ⟨r,l,i,j,t,m⟩ := cc u sz M p tot
  obtain ⟨x,b,z,g,y⟩ := (F i).row.pred r l
  obtain ⟨w,d,q,k,e⟩ := (F j).row.pred z (g.trans l)
  let o : (F i).row.dom := ⟨x,b⟩
  let f : (F j).row.dom := ⟨w,d⟩
  obtain ⟨lt,sub⟩ := hist i j t o f ⟨q,k.trans y,e⟩
  refine ⟨q,k.trans (g.trans l),_,_,lt,down _ _ _ (k.trans y) ((F i).ok o),
    down _ _ _ e ((F j).ok f),(F i).contains o,(F j).contains f,sub,?_⟩
  intro b p h
  obtain ⟨r',n,v,w,c,x,t⟩ := m b p (h.trans (k.trans g))
  exact ⟨r',n,v,w,read i b v o r' (n.trans (h.trans (k.trans y))) c,
    read j b w f r' (n.trans (h.trans e)) x,t⟩



theorem at_height {m : ℕ} (c : ∀ j ≤ m, CollectsAt (width j) P) :
    Pools P (height m) (width m) (height (m+1)) := by
  refine ⟨?_,height_le m,rfl,c m le_rfl,?_,?_⟩
  · cases m
    · exact isRegular_aleph0
    exact (height_reg _).reg
  · cases m with
    | zero => exact Grove.finite_bounded
    | succ m =>
      intro A B
      exact Grove.bound_succ (infinite m) (c m (Nat.le_succ _))
  intro V U sz
  cases m with
  | zero => exact Delta.finite_roots U sz
  | succ m =>
    have sub : {s : Set V | s ⊆ U ∧ #s < height (m+1)} ⊆ {s | s ⊆ U ∧ #s ≤ width m} :=
      fun _ l => ⟨l.1,Order.lt_succ_iff.mp l.2⟩
    have pow : width (m+1) ^ width m = width (m+1) := by
      rw [width,← power_mul,mul_eq_self (infinite m)]
    exact (mk_le_mk_of_subset sub).trans ((mk_bounded_subset_le U _).trans
      ((power_le_power_right (max_le sz (infinite (m+1)))).trans_eq pow))

theorem after_table {m n : ℕ} (it : Iterated n P) (l : m ≤ n)
    {R : Type} [Preorder R]
    {G : Ranked R (Grove.Stage P (height m) (height (m+1)) I) (height (m+1))}
    (f : G.Fuses (width m)) (j : ℕ) (h : j ≤ m) :
    Pools R (height j) (width j) (height (j+1)) := by
  apply at_height
  intro i t
  have le := increasing.monotone (t.trans h)
  exact f.collect le ((Grove.Stage.adjusted_fusion (I := I) it l).collect le (it.collect i))

end Pools
end Continuum.Preparation.Batch
end
