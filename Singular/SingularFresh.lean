import SingularLadder
import Continuum.FreshValues
/-! At the singular of countable cofinality a separated family of size K
already defeats lists of size K. No chain condition on the final order. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Missing
open Continuum SmallName Internal Language Value Cardinal Preparation Batch SingularProduct
open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
open FiniteHeight (base)
variable {P : Type} [Preorder P] {T : Trees} {κ : Cardinal.{0}}

theorem columns (h : Properties T) : ∃ C : Bits → ℕ → Value (Visible T), Separated C := by
  obtain ⟨e,separate⟩ := h.2.2.2.2.1
  refine ⟨fun x n => Write.side (Write.table T) (e (x,n)) true,?_⟩
  intro x y p agree
  by_contra ne
  obtain ⟨r,l,n,a,b⟩ := separate x y ne p
  have d := (Write.sideAtTable _ _).mp ((agree n r l).mp ((Write.sideAtTable _ _).mpr a))
  exact Bool.false_ne_true (Option.some.inj (b.symm.trans d))

theorem mix {C : Bits → ℕ → Value P} (sep : Separated C)
    (pr : Preserved P K) (lt : κ < K) (Y : Continuum.Index κ → ℕ → Value P) :
    ∃ R : ℕ → Value P, ∀ i p, ¬ ∀ k, Same p (R k) (Y i k) := by
  let F (i : Continuum.Index κ) := matchCode C (Y i)
  let U := {q : P | ∃ j : Bits, ∀ r ≤ q, ∀ i, ¬(F i j).atCond r}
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

theorem diagonal {C : Bits → ℕ → Value P} (sep : Separated C)
    (pr : Preserved P K) (Y : Bits → ℕ → Value P) :
    ∃ R : ℕ → Value P, ∀ i p, ¬ ∀ k, Same p (R k) (Y i k) := by
  have lt (n : ℕ) : base n < K := aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _)
  let e (n : ℕ) (j : Continuum.Index (base n)) : Bits :=
    Continuum.Index.ofOrd (Continuum.Index.rank j)
      ((Continuum.Index.rank_lt _).trans (ord_lt_ord.mpr (lt n)))
  have covers (i : Bits) : ∃ n, ∃ j, e n j = i := by
    obtain ⟨n,k⟩ := cofinal _ (lt_ord.mp (Continuum.Index.rank_lt i))
    refine ⟨2*n+2,Continuum.Index.ofOrd (Continuum.Index.rank i) (lt_ord.mpr k),Continuum.Index.rank_inj ?_⟩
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
theorem missing [Nonempty P] {C : Bits → ℕ → Value P} (sep : Separated C)
    (pr : Preserved P K) (X : Candidates K P) :
    ∃ x : Candidates K P, ∀ p, (x.val ⊆ᴮ ground P Ordinal.omega0).atCond p ∧
      ((x.val ∈ᴮ X.val)ᶜ).atCond p := by
  obtain ⟨I,sz,g,cl,i,hi⟩ := X.property
  obtain ⟨e⟩ : Nonempty (I ↪ Bits) :=
    (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  let A := Coordinates.nat P
  let Y := Function.extend e (fun j => A.trace (g j)) (fun _ _ => ⊥)
  obtain ⟨r,h⟩ := diagonal sep pr Y
  have inf := show ℵ₀ ≤ K from aleph0_le_aleph _
  have small : Packed (K) (A.write r) :=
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


theorem newReal [Nonempty (Visible T)] (h : Properties T) (X : Candidates K (Visible T)) :
    ∃ x : Candidates K (Visible T), ∀ p,
      (x.val ⊆ᴮ ground (Visible T) Ordinal.omega0).atCond p ∧ ((x.val ∈ᴮ X.val)ᶜ).atCond p := by
  obtain ⟨_,sep⟩ := columns h
  exact missing sep (keepsCard h.2.2.1 _) X

end Singular.Missing
end
