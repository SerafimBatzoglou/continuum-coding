import SingularWideReceipt
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Fresh
open Continuum SmallName Internal Language Value Cardinal Preparation Batch SingularProduct
open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
open SingularProduct.Moving (Scale Wiring Stage Columns select Result)
variable {P : Type} [Preorder P] {κ μ : Cardinal.{0}}
    {S : Scale κ} {T : Moving.Table κ} {R : Type} [Preorder R] {w : Wiring κ R (Columns κ)}
theorem columns (h : Result S T w) :
    ∃ C : Continuum.Index κ → ℕ → Value (Stage S T w), Separated C := by
  refine ⟨fun x n => ((select w).stored S T).bit (w (.inr (x,n))),?_⟩
  intro x y p agree
  by_contra ne
  obtain ⟨r,l,n,a,b⟩ := h.columns p x y ne
  exact b r le_rfl ((agree n r l).mp a)

theorem keeps (h : Result S T w) (sm : #R ≤ S.width 0) : Preserved (Stage S T w) κ := by
  intro α lt p f total single onto
  have small := (mk_toType α).trans_lt (lt_ord.mp lt)
  have fn : FunctionAt f p := ⟨total,single⟩
  obtain ⟨n,l⟩ := S.reaches _ small
  let ρ := S.width (n+1)
  have reg : RegularHeight ρ := ⟨S.reg _,S.wide _⟩
  have big : #R < ρ := sm.trans_lt (S.increasing (Nat.zero_lt_succ n))
  have later : #α.ToType < ρ := l.trans (S.increasing (Nat.lt_succ_self n))
  have cap : #(Continuum.Index ρ) ≤ #(Continuum.Index κ) := by
    rw [mk_ord_toType,mk_ord_toType]
    exact (S.wideLt _).le
  obtain ⟨e⟩ := (le_def _ _).mp cap
  let _ := Continuum.Index.nonempty reg.unct.le
  let a := Function.invFun e
  have g := push_fn fn a
  apply h.regular _ reg big α (lt_ord.mpr ((mk_toType α).symm.trans_lt later)) p _ g.total g.single
  intro j
  obtain ⟨y,equ⟩ := Function.invFun_surjective e.injective j
  apply (some_at ..).mpr
  intro q k
  obtain ⟨r,d,i,m⟩ := (some_at ..).mp (onto y) q k
  exact ⟨r,d,i,(le_iSup (fun u : Set.Ici j => push f a i u.val)
    ⟨a y,equ.ge⟩) r (push_le f a i y r m)⟩


theorem regular (h : Result S T w) (sm : #R ≤ S.width 0) :
    RegularIn (Order.succ κ) (Stage S T w) :=
  h.regular _ ⟨isRegular_succ S.infκ,S.infκ.trans_lt (Order.lt_succ _)⟩
    (sm.trans_lt ((S.wideLt 0).trans (Order.lt_succ _)))

theorem capacity (h : Result S T w) (sm : #R ≤ S.width 0) :
    Collects κ (Stage S T w) := smallCollection S.infκ h.size (regular h sm)

theorem mix {C : Continuum.Index κ → ℕ → Value P} (sep : Separated C)
    (pr : Preserved P κ) (lt : μ < κ) (Y : Continuum.Index μ → ℕ → Value P) :
    ∃ R : ℕ → Value P, ∀ i p, ¬ ∀ k, Same p (R k) (Y i k) := by
  let F (i : Continuum.Index μ) := matchCode C (Y i)
  let U := {q : P | ∃ j : Continuum.Index κ, ∀ r ≤ q, ∀ i, ¬(F i j).atCond r}
  have denseU (p : P) : ∃ q ≤ p, q ∈ U := by
    by_contra h
    refine no_partial (p := p) pr lt F (fun _ _ _ _ _ => sep.unique) ?_
    intro y
    apply (some_at ..).mpr
    intro q l
    by_contra! no
    exact h ⟨q,l,y,no⟩
  obtain ⟨A,sub,anti,pred⟩ := antichain U
  choose j hj using fun a : A => sub a.property
  let R (k : ℕ) := ⨆ a : A, cone a.val ⊓ C (j a) k
  have localEq (a : A) (k : ℕ) : Same a.val (R k) (C (j a) k) := by
    intro q l
    constructor
    · intro m
      apply Value.regular
      intro r d
      obtain ⟨w,z,b,e,v⟩ := (some_at ..).mp m r d
      obtain ⟨t,s,u⟩ := e w le_rfl
      have same : a = b := Subtype.ext (by_contra fun ne =>
        anti a.property b.property ne ⟨t,s.trans (z.trans (d.trans l)),u⟩)
      subst b
      exact ⟨w,z,v⟩
    · intro m
      exact (le_iSup (fun a : A => cone a.val ⊓ C (j a) k) a) q
        ⟨fun _ d => ⟨_,le_rfl,d.trans l⟩,m⟩
  refine ⟨R,?_⟩
  intro i p h
  obtain ⟨q,l,u⟩ := denseU p
  obtain ⟨a,m,r,d,e⟩ := pred _ u
  apply hj ⟨a,m⟩ r e i
  apply (all_at ..).mpr
  intro k
  apply (reads_iff ..).mpr
  intro s z
  exact (h k s (z.trans (d.trans l))).symm.trans (localEq ⟨a,m⟩ k s (z.trans e))

theorem diagonal (S : Scale κ) {C : Continuum.Index κ → ℕ → Value P} (sep : Separated C)
    (pr : Preserved P κ) (Y : Continuum.Index κ → ℕ → Value P) :
    ∃ R : ℕ → Value P, ∀ i p, ¬ ∀ k, Same p (R k) (Y i k) := by
  have lt (n : ℕ) : S.width n < κ := S.wideLt n
  let e (n : ℕ) (j : Continuum.Index (S.width n)) : Continuum.Index κ :=
    Continuum.Index.ofOrd (Continuum.Index.rank j)
      ((Continuum.Index.rank_lt _).trans (ord_lt_ord.mpr (lt n)))
  have covers (i : Continuum.Index κ) : ∃ n, ∃ j, e n j = i := by
    obtain ⟨n,k⟩ := S.reaches _ (lt_ord.mp (Continuum.Index.rank_lt i))
    refine ⟨n,Continuum.Index.ofOrd (Continuum.Index.rank i) (lt_ord.mpr k),Continuum.Index.rank_inj ?_⟩
    simp only [e,Continuum.Index.rank_ofOrd]
  choose f hf using fun n => mix sep pr (lt n) (fun j k => Y (e n j) (Nat.pair n k))
  refine ⟨fun k => f k.unpair.1 k.unpair.2,?_⟩
  intro i p agree
  obtain ⟨n,j,rfl⟩ := covers i
  apply hf n j p
  intro k
  simpa only [Nat.unpair_pair] using agree (Nat.pair n k)


/-- Adapt the arbitrary-collection argument of Continuum.FreshValues to
the preceding diagonal real. -/
theorem missing (S : Scale κ) [Nonempty P] {C : Continuum.Index κ → ℕ → Value P} (sep : Separated C)
    (pr : Preserved P κ) (X : Candidates κ P) :
    ∃ x : Candidates κ P, ∀ p, (x.val ⊆ᴮ ground P Ordinal.omega0).atCond p ∧
      ((x.val ∈ᴮ X.val)ᶜ).atCond p := by
  obtain ⟨I,sz,g,cl,i,hi⟩ := X.property
  obtain ⟨e⟩ : Nonempty (I ↪ Continuum.Index κ) :=
    (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  let A := SmallName.Coordinates.nat P
  let Y := Function.extend e (fun j => A.trace (g j)) (fun _ _ => ⊥)
  obtain ⟨r,h⟩ := diagonal S sep pr Y
  have inf := show ℵ₀ ≤ κ from S.infκ
  have small : Packed (κ) (A.write r) :=
    A.packed_write inf (mk_nat.le.trans inf) (fun k => Packed.ground_packed inf _
      ((Ordinal.card_le_card (Ordinal.natCast_lt_omega0 k).le).trans
        (Ordinal.card_omega0.le.trans inf))) _
  refine ⟨⟨_,small⟩,fun p => ⟨?_,?_⟩⟩
  · rw [bSet.subset_unfold',all_at]
    intro z
    apply (imp_at ..).mpr
    intro q _ hz
    apply Value.regular
    intro s l
    obtain ⟨u,d,k,_,a⟩ := (raw_member ..).mp hz s l
    exact ⟨u,d,mem_subst (eq_flip a) (eq_refl _ _) (mem_lt (Ordinal.natCast_lt_omega0 k) u)⟩
  · intro q _ a
    change (A.write r ∈ᴮ X.val).atCond q at a
    rw [← hi,raw_member] at a
    obtain ⟨s,_,j,_,b⟩ := a q le_rfl
    obtain ⟨t,eq⟩ := cl i j
    rw [← eq] at b
    apply h (e t) s
    intro k u d
    have y : Y (e t) = A.trace (g t) := e.injective.extend_apply ..
    rw [y,← A.trace_write r]
    exact (Internal.eq_iff ..).mp b (A.point k) u d



theorem newReal [Nonempty (Stage S T w)] (h : Result S T w) (sm : #R ≤ S.width 0)
    (X : Candidates κ (Stage S T w)) : ∃ x : Candidates κ (Stage S T w), ∀ p,
      (x.val ⊆ᴮ ground (Stage S T w) Ordinal.omega0).atCond p ∧ ((x.val ∈ᴮ X.val)ᶜ).atCond p := by
  obtain ⟨_,sep⟩ := columns h
  exact missing S sep (keeps h sm) X

end Singular.Wide.Fresh
end
