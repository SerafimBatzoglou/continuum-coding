import OmegaAD.Assign

/-! If the scheduled name is Suslin in the final order, it cannot be
in the active region. The club embedding can then be lifted. -/
noncomputable section
namespace OmegaAD.FS
open Continuum Forcing Selection Set Cardinal Tree Value Pattern Logic BooleanTest
variable {e : Table} {T : I → Ground} {S : Rules} {N : Next} {i : J}

theorem killed (cc : ChainCondition ℵ₁ (Final S)) (h : Planned (tasks e T N) S)
    (i : J) (p : Final S) (a : (active e T (N i (prior S i))).atCond ((restrictTo S i).proj p))
    (sus : (Sus (single (liftRel (restrictTo S i) (N i (prior S i))))).atCond p) : False := by
  let D (k : ℕ) (b : I) (x : Vec ℕ 1) (q : Final S) :=
    x 0 = 0 ∧ q.val.val (i,(b,0)) = some k
  have d (k) : Persistent (D k) := fun _ _ _ _ l u => ⟨u.1,Partial.mono l u.2⟩
  have high : High (fun b x q => ∃ k, D k b x q) p := by
    intro q _ b
    obtain ⟨r,l,k,v⟩ := total h q i (inc b,0)
    exact ⟨r,l,_,inc_higher b,fun _ => 0,k,rfl,v⟩
  obtain ⟨q,l,k,g⟩ := high_color (cp_cc cc) d high
  have leg : ∀ b x r, D k b x r → Labels b x := by
    intro _ _ _ u j _
    rw [Subsingleton.elim j 0]
    exact u.1
  obtain ⟨r,m,b,c,_,x,y,⟨u,s⟩,⟨v,t⟩,w⟩ := meet_of_sus sus true q l (D k) (d k) leg g
  change (N i (prior S i) b (x 0) c (y 0)).atCond ((restrictTo S i).proj r) at w
  rw [u,v] at w
  exact allowed h r (subset_univ (Iio i)) (b,0) (c,0) k s t _ le_rfl
    ⟨Value.down _ ((restrictTo S i).mono (m.trans l)) a,w⟩

theorem prime {book : J → Book} (co : Cofinal book) (cc : ChainCondition ℵ₁ (Final S))
    (h : Planned (tasks e T (list book)) S) : Primal e T (Final S) := by
  intro R p normal sus
  obtain ⟨i,rfl⟩ := scheduled co cc R
  let π := restrictTo S i
  let A := list book i (prior S i)
  have n : (Rel.normal A).atCond (π.proj p) := by
    change (pull π (Rel.normal A)).atCond p
    rw [pl_normal]
    exact normal
  have b : ∃ q ≤ π.proj p, receives e T A q := by
    by_contra! no
    exact killed cc h i p ⟨n,descend_sus π sus,no⟩ sus
  obtain ⟨q,l,u⟩ := b
  exact lift_receives π u l

theorem solve (as61 : AS61) (base : GroundCC e T) {f : Paint} (paint : Paints e T f)
    (u : e.Single) (all : ∀ z, e.Covers z) (g : Diamond e.guess)
    {book : J → Book} (co : Cofinal book) (h : Planned (tasks e T (list book)) S) :
    Conclusions (Final S) := by
  have pr := final_cc as61 base h
  exact ccc_conclusion pr.protectedTrees paint (prime co (ccc pr) h)
    u all g (ccc pr) (Preparation.DenseSize.of_size (stage_size _ _))

end OmegaAD.FS
