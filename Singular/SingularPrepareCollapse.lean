import SingularPrepareShort
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


open SingularProduct.Moving.Bound
variable {f : I → Y → Value (Cond P ν Δ)} {u v : Term P ν Δ}

theorem larger (inf : ℵ₀ ≤ ν) (i : Ix ν) : ∃ j, i < j := by
  refine ⟨Continuum.Index.ofOrd _ ((isSuccLimit_ord inf).succ_lt (Continuum.Index.rank_lt i)),
    Continuum.Index.rank_lt_rank.mp ?_⟩
  rw [Continuum.Index.rank_ofOrd]
  exact Order.lt_succ _

theorem append (inf : ℵ₀ ≤ ν) (u : Term P ν Δ) (p : P) (y : Ix Δ) :
    ∃ q ≤ p, ∃ w ≤ u, ∃ i, w.graph q i y := by
  obtain ⟨q,l,i,h⟩ := u.small p
  obtain ⟨j,d⟩ := larger inf i
  let g (t : P) (a : Ix ν) (b : Ix Δ) := u.graph t a b ∨ (t ≤ q ∧ a = i ∧ b = y)
  refine ⟨q,l,⟨g,?_,?_,?_⟩,fun _ _ _ => Or.inl,i,Or.inr ⟨le_rfl,rfl,rfl⟩⟩
  · rintro t r k a b (m|⟨e,rfl,rfl⟩)
    · exact Or.inl (u.down k m)
    exact Or.inr ⟨k.trans e,rfl,rfl⟩
  · intro t a b c m n
    rcases m with m|⟨e,rfl,rfl⟩
    · rcases n with n|⟨f,rfl,rfl⟩
      · exact u.single m n
      exact (lt_irrefl _ (h _ f _ _ m)).elim
    rcases n with n|⟨_,_,rfl⟩
    · exact (lt_irrefl _ (h _ e _ _ n)).elim
    rfl
  intro r
  obtain ⟨s,k,b,m⟩ := u.small r
  refine ⟨s,k,max b j,?_⟩
  rintro t a i' y' (e|⟨_,rfl,rfl⟩)
  · exact (m t a i' y' e).trans_le (le_max_left _ _)
  exact d.trans_le (le_max_right _ _)

def generic (i : Ix ν) (y : Ix Δ) : Value (Cond P ν Δ) :=
  close fun t => t.term.graph t.base i y

theorem atGeneric {i : Ix ν} {y : Ix Δ} {t : Cond P ν Δ} (h : t.term.graph t.base i y) :
    (generic i y).atCond t :=
  fun s l => ⟨s,le_rfl,l.2 _ le_rfl _ _ (t.term.down l.1 h)⟩

theorem collapse (inf : ℵ₀ ≤ ν) (pos : 0 < β) (sm : β.card ≤ Δ) (p : Cond P ν Δ) :
    onto ν.ord β p := by
  obtain ⟨e⟩ : Nonempty (β.ToType ↪ Ix Δ) := (Cardinal.le_def _ _).mp
    ((mk_toType _).le.trans (sm.trans_eq (mk_ord_toType _).symm))
  apply First.totalize pos (fun i j => generic i (e j))
  · intro q _ i x y a b
    obtain ⟨r,l,u⟩ := a q le_rfl
    obtain ⟨t,k,v⟩ := b r l
    exact e.injective (t.term.single (k.2 _ le_rfl _ _ (r.term.down k.1 u)) v)
  intro j
  apply (some_at ..).mpr
  intro q _
  obtain ⟨r,d,w,k,i,a⟩ := append inf q.term q.base (e j)
  exact ⟨⟨r,w⟩,stronger d k,i,atGeneric a⟩

end Singular.Wide.Prepare
end
