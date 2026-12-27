import OmegaAD.Barrier

/-! Tree-like side orders. A predense countable family is seen by
every sufficiently high node. The trivial order is treated separately. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum Cardinal OmegaAD.Selection OmegaAD.Tree Set
variable {R : Type} [Preorder R] {T : Ground}

structure Rank (R : Type) [Preorder R] where
  lev : R → I
  follows : ∀ x y : R, Compatible y x → lev x < lev y → y ≤ x

namespace Rank
variable (K : Rank R)

theorem cover (cc : ChainCondition ℵ₁ R) (D : Set R) (s : ∀ r, ∃ t ≤ r, t ∈ D) :
    ∃ b : I, ∃ A ⊆ D, A.Countable ∧ ∀ y, b < K.lev y → ∃ x ∈ A, y ≤ x := by
  obtain ⟨A,h,k,j⟩ := antichain D
  have m := cc.thin k
  obtain ⟨b,e⟩ := smallBound m (fun x : A => K.lev x.val)
  refine ⟨b,A,h,countable_coe_iff.mp (mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp m)),?_⟩
  intro y l
  obtain ⟨t,d,u⟩ := s y
  obtain ⟨x,f,z,w,q⟩ := j t u
  exact ⟨x,f,K.follows _ _ ⟨z,w.trans d,q⟩ ((e ⟨x,f⟩).trans l)⟩

theorem joint (cc : ChainCondition ℵ₁ R) (up : ∀ r b, ∃ s ≤ r, b < K.lev s) :
    Joint R := by
  intro X _ D dense mono r
  choose f A h _ w using fun x => K.cover cc {t | D x t} (dense x)
  obtain ⟨b,m⟩ := smallBound (mk_le_aleph0.trans_lt aleph0_lt_aleph_one) f
  obtain ⟨s,k,l⟩ := up r b
  refine ⟨s,k,fun x => ?_⟩
  obtain ⟨y,g,e⟩ := w x s ((m x).trans l)
  exact mono x y s e (h x g)

end Rank

structure Side (R : Type) [Preorder R] where
  high : R → I → Prop
  cover : ∀ D : Set R, (∀ r, ∃ t ≤ r, t ∈ D) →
    ∃ b, ∃ A ⊆ D, A.Countable ∧ ∀ y c, b < c → high y c → ∃ x ∈ A, y ≤ x

def ordinary : Side Unit where
  high _ _ := True
  cover D h := by
    obtain ⟨x,_,e⟩ := h ()
    exact ⟨nat 0,{x},singleton_subset_iff.mpr e,countable_singleton _,
      fun y _ _ _ => ⟨x,rfl,(Subsingleton.elim y x).le⟩⟩

def Rank.side (K : Rank R) (cc : ChainCondition ℵ₁ R) : Side R where
  high y c := K.lev y = c
  cover D h := by
    obtain ⟨b,A,u,v,g⟩ := K.cover cc D h
    exact ⟨b,A,u,v,fun y _ l e => g y (l.trans_eq e.symm)⟩

namespace Request
variable (U : Request T R) (K : Side R)
abbrev Small (T : Ground) := {s : Set (Cond T) // s.Countable}

def Valid (p : Cond T) (v : Word ℕ) :=
  0 < v.n ∧ Function.Injective v.node ∧ v.Above (p.pay p.ht)

def Select (p : Cond T) (a : I) (w : Word ℕ) (S : Set (Cond T)) (r : R) :=
  ∃ q ∈ S, q ≤ p ∧ q.ht ≤ a ∧ w.Above (q.value a) ∧ U.hit q r

structure Guide where
  cutoff : Cond T → Word ℕ → I
  bound : Cond T → I → Word ℕ → I
  pool : Cond T → I → Word ℕ → Small T
  reads : ∀ p v, Valid p v → ∀ a > cutoff p v, ∀ w, Word.Legal a w →
    Word.map (T.anc p.ht a) w = v → ∀ δ > bound p a w, ∀ r, K.high r δ →
      U.Select p a w (pool p a w).val r

def cutoff (u : Aux T R) (p : Cond T) (v : Word ℕ) : I := by
  classical
  exact if e : Valid p v then (U.barrier u e.1 e.2.1 e.2.2).choose else nat 0

theorem pool (p : Cond T) (a : I) (w : Word ℕ) :
    ∃ b, ∃ S : Small T, (∀ r, ∃ s ≤ r, U.Good p a w s) →
      ∀ δ > b, ∀ r, K.high r δ → U.Select p a w S.val r := by
  by_cases h : ∀ r, ∃ s ≤ r, U.Good p a w s
  · obtain ⟨b,A,x,y,g⟩ := K.cover {s | U.Good p a w s} h
    choose q hq l e t using fun r : A => x r.property
    let _ := y.to_subtype
    refine ⟨b,⟨range q,countable_range q⟩,fun _ δ d r z => ?_⟩
    obtain ⟨s,m,j⟩ := g r δ d z
    exact ⟨_,mem_range_self ⟨s,m⟩,hq _,l _,e _,U.side j (t _)⟩
  exact ⟨nat 0,⟨∅,countable_empty⟩,fun g => (h g).elim⟩

theorem guide (u : Aux T R) : Nonempty (U.Guide K) := by
  choose b f j using U.pool K
  refine ⟨U.cutoff u,b,f,?_⟩
  intro p v h a g w d e
  rw [cutoff,dite_eq_left h] at g
  exact j p a w ((U.barrier u h.1 h.2.1 h.2.2).choose_spec a g w d e)

end Request
end OmegaAD.Spec
