import SingularPossibles
/-! Uniform transfer of range requirements from a closed product times
an old order times Cohen to the old order alone. -/
noncomputable section
namespace SingularProduct.Moving.Bound
open Continuum Cardinal Set Value Preparation.Batch
variable {I Y X P Q : Type} [Preorder P] [Preorder Q]
    {p : P} {q : Q} {c : Cohen X Bool} {μ : Cardinal.{0}}

def Hit (f : I → Y → Value P) (p : P) (R : Y → Prop) :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ i y, (f i y).atCond r ∧ R y

def Transfer (f : I → Y → Value P) (p : P) (q : Q) :=
  ∃ g : I → Y → Value Q, FunctionAt g q ∧ ∀ R, Hit f p R → Hit g q R

theorem finiteTransfer {f : I → Y → Value P} (fn : FunctionAt f p) (q : Q) (si : #I < ℵ₀) :
    Transfer f p q := by
  obtain ⟨r,l,d⟩ := finiteValues fn si
  choose a b using d
  refine ⟨fun i y => Value.const Q (y = a i),⟨?_,?_⟩,?_⟩
  · exact fun i => (some_at ..).mpr fun t _ => ⟨t,le_rfl,_,rfl⟩
  · exact fun _ _ _ _ _ x y => Eq.trans x (Eq.symm y)
  · intro R h t _
    obtain ⟨s,k,i,y,u,v⟩ := h r l
    exact ⟨t,le_rfl,i,y,fn.single s (k.trans l) i y _ u ((f i _).down k (b i)),v⟩

theorem numbering (a : Y) : ∃ e : Set Y → ℕ → Y,
    ∀ s : Set Y, s.Finite → ∀ y ∈ s, ∃ j, e s j = y := by
  classical
  have k (s : Set Y) : ∃ g : ℕ → Y, s.Finite → ∀ y ∈ s, ∃ j, g j = y := by
    by_cases m : s.Finite ∧ s.Nonempty
    · let _ := m.1.fintype
      obtain ⟨x,h⟩ := m.2
      have : Nonempty s := ⟨⟨x,h⟩⟩
      obtain ⟨f,t⟩ := exists_surjective_nat s
      refine ⟨fun j => (f j).val,fun _ y z => ?_⟩
      obtain ⟨j,d⟩ := t ⟨y,z⟩
      exact ⟨j,congrArg Subtype.val d⟩
    exact ⟨fun _ => a,fun l y z => (m ⟨l,y,z⟩).elim⟩
  exact Classical.axiomOfChoice k

theorem low {f : I → Y → Value (P × Q × Cohen X Bool)} (fn : FunctionAt f (p,q,c))
    (inf : ℵ₀ ≤ μ) (cl : Through μ P) (si : #I ≤ μ) (sq : #Q ≤ μ) :
    Transfer f (p,q,c) q := by
  rcases lt_or_ge (#I) ℵ₀ with k|k
  · exact finiteTransfer fn _ k
  obtain ⟨a⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans_le k).ne'
  obtain ⟨_,_,y,_⟩ := (some_at ..).mp (fn.total a) _ le_rfl
  obtain ⟨e,he⟩ := numbering y
  obtain ⟨t,l,cover⟩ := freeze fn inf cl si sq
  obtain ⟨idx⟩ : Nonempty (I ≃ I × ℕ × ℕ) := Cardinal.eq.mp (by
    simp only [mk_prod,lift_id,mk_nat,mul_eq_self le_rfl]
    exact (mul_eq_left k k aleph0_pos.ne').symm)
  let g (i : I) (y : Y) := close (fun v : Q =>
    stable f c (idx i).1 (idx i).2.1 t v ∧
      e (candidates f c (idx i).1 (idx i).2.1 t v) (idx i).2.2 = y)
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i
    apply (some_at ..).mpr
    intro v h
    obtain ⟨w,d,m⟩ := cover (idx i).1 (idx i).2.1 v h
    refine ⟨w,d,e (candidates f c (idx i).1 (idx i).2.1 t w) (idx i).2.2,?_⟩
    exact fun r k => ⟨r,le_rfl,stableDown m le_rfl k,by rw [m _ le_rfl _ k]⟩
  · intro v _ i u w h b
    obtain ⟨r,d,m,a⟩ := h v le_rfl
    obtain ⟨s,j,_,z⟩ := b r d
    rw [m _ le_rfl _ j] at z
    exact a.symm.trans z
  · intro R h v b
    obtain ⟨⟨u,r,d⟩,m,i,z,w,a⟩ := h (t,v,c) ⟨l,b,le_rfl⟩
    obtain ⟨s,j,stableS⟩ := cover i (length d) r (m.2.1.trans b)
    have mem : z ∈ candidates f c i (length d) t s := by
      rw [← stableS u m.1 s le_rfl]
      exact ⟨d,m.2.2,le_rfl,(f i z).down (show (u,s,d) ≤ (u,r,d) from ⟨le_rfl,j,le_rfl⟩) w⟩
    obtain ⟨o,oEq⟩ := he _ (finite fn i _ l (j.trans (m.2.1.trans b))).1 z mem
    refine ⟨s,j.trans m.2.1,idx.symm (i,length d,o),z,?_,a⟩
    intro v k
    refine ⟨v,le_rfl,?_⟩
    simp only [Equiv.apply_symm_apply]
    exact ⟨stableDown stableS le_rfl k,by rw [stableS t le_rfl v k,oEq]⟩

end SingularProduct.Moving.Bound
end
