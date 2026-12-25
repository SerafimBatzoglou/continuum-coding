module

public import Continuum.Nodes
public import Continuum.BooleanLaws

/-! # Product criterion for preservation and first branches at general heights -/

@[expose] public section
noncomputable section
namespace Continuum
open Cardinal Set Value

variable {ρ τ : Cardinal.{0}} {P R : Type} [Preorder P] [Preorder R]

theorem ChainCondition.thin (cc : ChainCondition ρ P) {t : Set P}
    (anti : t.Pairwise Incompatible) : #t < ρ := by
  by_contra! big
  obtain ⟨i,j,ne,c⟩ := cc.many (fun x : t => x.val) big
  exact anti i.property j.property (fun e => ne (Subtype.ext e)) c

/-- The bounded-index form of the forced chain condition. A name can be
partial, with more than one value per index. Entries at different
indices must be incompatible wherever both are present. -/
def PreservesCC (ρ : Cardinal.{0}) (P R : Type) [Preorder P] [Preorder R] :=
  ∀ p : P, ∀ X : Index ρ → R → Value P,
    (∀ q ≤ p, ∀ i j, i ≠ j → ∀ x y,
      (X i x).atCond q → (X j y).atCond q → Incompatible x y) →
    ∃ q ≤ p, ∃ a, ∀ r ≤ q, ∀ i x, (X i x).atCond r → i < a

theorem PreservesCC.product (reg : RegularHeight ρ) (cc : ChainCondition ρ (P × R)) :
    PreservesCC ρ P R := by
  intro p X conflict
  let s := {i | ∃ x q, q ≤ p ∧ (X i x).atCond q}
  choose x q le h using fun i : s => i.property
  have sz : #s < ρ := by
    by_contra! big
    obtain ⟨i,j,ne,z,a,b⟩ := cc.many (fun i => (q i,x i)) big
    exact conflict z.1 (a.1.trans (le i)) _ _ (fun e => ne (Subtype.ext e)) _ _
      ((X _ _).down a.1 (h i)) ((X _ _).down b.1 (h j)) ⟨z.2,a.2,b.2⟩
  obtain ⟨a,ha⟩ := reg.strict_bound sz (fun i => i.val)
  exact ⟨p,le_rfl,a,fun r l i v m => ha ⟨i,v,r,l,m⟩⟩

theorem PreservesCC.iff_product (reg : RegularHeight ρ) (cc : ChainCondition ρ P) :
    PreservesCC ρ P R ↔ ChainCondition ρ (P × R) := by
  refine ⟨?_,product reg⟩
  intro h f
  by_contra! no
  let X (i) (x : R) : Value P := close fun p => p ≤ (f i).1 ∧ x = (f i).2
  have ex (p : P) : ∃ q ≤ p, ∃ a, ∀ i, Compatible q (f i).1 → i < a := by
    have conf (q : P) (_ : q ≤ p) (i j) (ne : i ≠ j) (x y)
        (u : (X i x).atCond q) (v : (X j y).atCond q) : Incompatible x y := by
      obtain ⟨r,l,m,rfl⟩ := u q le_rfl
      obtain ⟨s,k,n,rfl⟩ := v r l
      rintro ⟨z,a,b⟩
      exact no i j ne ⟨(s,z),⟨k.trans m,a⟩,⟨n,b⟩⟩
    obtain ⟨q,l,a,b⟩ := h p X conf
    refine ⟨q,l,a,?_⟩
    rintro i ⟨r,k,n⟩
    exact b r k i (f i).2 (fun s t => ⟨s,le_rfl,t.trans n,rfl⟩)
  let D := {q : P | ∃ a, ∀ i, Compatible q (f i).1 → i < a}
  obtain ⟨t,sub,anti,pred⟩ := antichain D
  choose a ha using fun q : t => sub q.property
  obtain ⟨i,lt⟩ := reg.strict_bound (cc.thin anti) a
  obtain ⟨r,l,m⟩ := ex (f i).1
  obtain ⟨q,hq,z,k,n⟩ := pred r m
  exact (lt ⟨q,hq⟩).asymm (ha ⟨q,hq⟩ i ⟨z,n,k.trans l⟩)

theorem PreservesCC.closed (reg : RegularHeight ρ) (cl : ShortClosed ρ P)
    (cc : ChainCondition ρ R) : PreservesCC ρ P R := by
  intro p X conflict
  by_contra! bad
  let D (a : Index ρ) (r : P) := ∃ i x, a ≤ i ∧ (X i x).atCond r
  have dense (a q) (l : q ≤ p) : ∃ r ≤ q, D a r := by
    obtain ⟨r,h,i,x,m,b⟩ := bad q l a
    exact ⟨r,h,i,x,b,m⟩
  obtain ⟨q,dec,ok⟩ := cl.sequence p D dense
  choose i x l m using fun a => (ok a).2
  have co : IsCofinal (range i) := fun a => ⟨_,mem_range_self a,l a⟩
  have big := reg.cof_eq.ge.trans (Order.cof_le co)
  choose f hf using fun a : range i => a.property
  obtain ⟨a,b,ne,c⟩ := cc.many (fun a => x (f a)) big
  obtain ⟨k,u,v⟩ := dec.directed_ge (f a) (f b)
  have diff : i (f a) ≠ i (f b) := by rw [hf,hf]; exact fun e => ne (Subtype.ext e)
  exact conflict _ (ok k).1 _ _ diff _ _ ((X _ _).down u (m _)) ((X _ _).down v (m _)) c

theorem PreservesCC.knaster (reg : RegularHeight ρ) (kn : PairKnaster ρ P)
    (cc : ChainCondition ρ R) : PreservesCC ρ P R :=
  product reg (kn.product_cc cc)

/-- The width argument only requires τ infinite. -/
theorem BranchDecisions.ground_of_cc {T : LevelTree ρ} {p : P}
    (B : BranchDecisions T p) (cc : ChainCondition τ P) (inf : ℵ₀ ≤ τ)
    (reg : RegularHeight ρ) (lt : τ < ρ) : T.HasBranch := by
  by_contra no
  obtain ⟨k,big⟩ := B.wide no reg lt
  have small : #(B.possible k) < τ := by
    by_contra! many
    choose q d using fun x : B.possible k => x.property
    obtain ⟨i,j,ne,c⟩ := cc.many q many
    exact ne (Subtype.ext (B.unique (d i) (d j) c))
  simp only [mk_prod,lift_id] at big
  exact (mul_lt_of_lt inf small small).not_ge big

end Continuum
end
