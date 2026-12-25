module

public import Continuum.IterationExact

/-! # Missing-tag groups for names chosen after the splitting forcing

Reindex a large family by κ, leaving every vertex name arbitrary. We
decide the countably many tags using just one row. The vertices themselves
may still vary in all the other rows. Free triples are Boolean events of
the canonical splitting functions.
-/

@[expose] public section
noncomputable section
namespace Continuum.A
open Cardinal Set Tags Value Presentation

variable {V : Type}

def entry (v : V) (δ y : Mu) : Value (A (V × Mu)) :=
  close fun p => (v,δ) ∈ p.dom ∧ p.val (v,δ) = y

theorem entry_of {v : V} {δ : Mu} {p : A (V × Mu)} (h : (v,δ) ∈ p.dom) :
    (entry v δ (p.val (v,δ))).atCond p :=
  fun q qp => ⟨q,le_rfl,qp.1 h,qp.2 _ h⟩

theorem entry_total (v : V) (δ : Mu) : (⨆ y, entry v δ y) = ⊤ := by
  apply top_unique
  intro p _
  apply (some_at ..).mpr
  intro q _
  obtain ⟨r,rq,h⟩ := q.total (v,δ)
  exact ⟨r,rq,_,entry_of h⟩

theorem entry_unique {v : V} {δ y z : Mu} {p : A (V × Mu)}
    (a : (entry v δ y).atCond p) (b : (entry v δ z).atCond p) : y = z := by
  obtain ⟨q,qp,h,e⟩ := a p le_rfl
  obtain ⟨r,rq,_,f⟩ := b q qp
  exact e.symm.trans ((rq.2 _ h).symm.trans f)

theorem entry_inj {v w : V} (ne : v ≠ w) (p : A (V × Mu)) :
    ∃ r ≤ p, ∃ δ y z, y ≠ z ∧ (entry v δ y).atCond r ∧ (entry w δ z).atCond r := by
  obtain ⟨q,qp,h⟩ := separate p ne
  let z := Function.curry q.val
  obtain ⟨δ,d⟩ := Function.ne_iff.mp (h z (fun _ _ => rfl))
  let s := insert (v,δ) (insert (w,δ) q.dom)
  let r := make s ((q.small.insert _).insert _) q.val
  have le : r ≤ q := make_le (fun _ hx => Or.inr (Or.inr hx)) (fun _ _ => rfl)
  have a : (v,δ) ∈ r.dom := Or.inl rfl
  have b : (w,δ) ∈ r.dom := Or.inr (Or.inl rfl)
  have hm : r.Matches q.val := matches_make
  exact ⟨r,le.trans qp,δ,_,_,fun eq => d ((hm _ a).trans (eq.trans (hm _ b).symm)),
    entry_of a,entry_of b⟩

/-- A finite or countable initial segment certifies the first split. -/
def freeAt (i : Mu) (a b c : V) : Value (A (V × Mu)) :=
  ⨆ ν : Mu, (⨅ δ : Iio ν, ⨆ y : Mu,
    entry a δ y ⊓ (entry b δ y ⊓ entry c δ y)) ⊓
      (⨆ x : {t : Mu × Mu × Mu // G i t.1 t.2.1 t.2.2},
        entry a ν x.val.1 ⊓ (entry b ν x.val.2.1 ⊓ entry c ν x.val.2.2))

theorem force_free {a b c : V} {i : Mu} {p : A (V × Mu)}
    (h : ∀ z : V → Mu → Mu, p.Matches (Function.uncurry z) → Free (G i) z a b c) :
    (freeAt i a b c).atCond p := by
  apply (some_at ..).mpr
  intro q qp
  let z := Function.curry q.val
  have m : q.Matches (Function.uncurry z) := fun _ _ => rfl
  obtain ⟨ν,early,edge⟩ := h z (m.weaken qp)
  have few : (Iic ν).Countable := by
    rw [← Iio_union_right]
    exact (countable_coe_iff.mp (mu_initial ν)).union (countable_singleton _)
  let s : Set V := {a,b,c}
  have small : s.Countable := by simp [s]
  let r := make _ (q.small.union (small.prod few)) q.val
  have le : r ≤ q := make_le subset_union_left (fun _ _ => rfl)
  have see (v) (hv : v ∈ s) (δ) (hd : δ ≤ ν) : (entry v δ (z v δ)).atCond r := by
    have mem : (v,δ) ∈ r.dom := Or.inr ⟨hv,hd⟩
    have hm : r.Matches (Function.uncurry z) := matches_make
    rw [show z v δ = r.val (v,δ) from hm _ mem]
    exact entry_of mem
  have u := see a (by simp [s])
  have v := see b (by simp [s])
  have w := see c (by simp [s])
  refine ⟨r,le,ν,(all_at ..).mpr ?_,(some_at ..).mpr ?_⟩
  · intro δ
    obtain ⟨e,f⟩ := early δ δ.property
    have l : δ.val ≤ ν := le_of_lt δ.property
    apply (some_at ..).mpr
    exact fun t tr => ⟨t,le_rfl,z a δ,Value.down _ tr (u _ l),
      Value.down _ tr (e.symm ▸ v _ l),Value.down _ tr (f.symm ▸ w _ l)⟩
  · exact fun t tr => ⟨t,le_rfl,⟨(_,_,_),edge⟩,Value.down _ tr (u _ le_rfl),
      Value.down _ tr (v _ le_rfl),Value.down _ tr (w _ le_rfl)⟩

variable {B : Set Mu} {I L : Type}

abbrev VertexSet (B : Set Mu) := B × Kappa
abbrev SplitOrder (B : Set Mu) := A (VertexSet B × Mu)

/-- A named family indexed by a fixed large set, after reindexing. No
assumption that the family or any of its tags has been decided at p. -/
structure Petals (I L : Type) (p : SplitOrder B) where
  read : I → L → VertexSet B → Value (SplitOrder B)
  total : ∀ i l, (⨆ v, read i l v).atCond p
  disjoint : ∀ q ≤ p, ∀ i k l m v, (read i l v).atCond q →
    (read k m v).atCond q → i = k ∧ l = m
  tags : ∀ q ≤ p, ∀ i k l v w, (read i l v).atCond q →
    (read k l w).atCond q → v.1 = w.1

namespace Petals
variable {p : SplitOrder B} (F : Petals I L p)

/-- With a fixed set of indices every index belongs on every cone. -/
def lists (big : ℵ₁ < #I) {q : SplitOrder B} (qp : q ≤ p) : Lists I L (VertexSet B) q where
  member _ _ := True
  read i l v r := (F.read i l v).atCond r
  mem_mono _ _ _ _ := id
  read_mono _ _ _ _ _ le := Value.down _ le
  escape r _ t small := by
    have h : ∃ i, i ∉ t := by
      by_contra! no
      rw [show t = Set.univ from eq_univ_of_forall no,mk_univ] at small
      exact big.not_ge small
    obtain ⟨i,hi⟩ := h
    exact ⟨r,le_rfl,i,hi,trivial⟩
  dense i r rq _ l := (some_at ..).mp (F.total i l) r (rq.trans qp)
  distinct r rq i k _ _ := F.disjoint r (rq.trans qp) i k

def cross (i k m : I) (l : L) : Value (SplitOrder B) :=
  ⨆ a, ⨆ b, ⨆ c, F.read i l a ⊓ (F.read k l b ⊓ (F.read m l c ⊓ freeAt a.1.val a b c))

def supplied (j : Mu) : Value (SplitOrder B) :=
  ⨆ Y : (Slot j × ℕ) ↪ I, ⨅ b, ⨅ u, ⨅ w, ⨅ _ : K (rep j) b u w,
    ⨅ n, ⨅ m, ⨅ k, ⨅ l, F.cross (Y (b,n)) (Y (u,m)) (Y (w,k)) l

theorem groups [Countable L] (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (big : ℵ₁ < #I) {j : Mu} (miss : j ∉ B) : (F.supplied j).atCond p := by
  obtain ⟨a⟩ := mk_ne_zero_iff.mp ((aleph0_pos.trans aleph0_lt_aleph_one).trans big).ne'
  apply (some_at ..).mpr
  intro q qp
  obtain ⟨s,sq,f,read⟩ := decide_list q (fun l v r => (F.read a l v).atCond r)
    (fun _ _ _ _ le => Value.down _ le)
    (fun r rq l => (some_at ..).mp (F.total a l) r (rq.trans qp))
  let tag := fun l => (f l).1.val
  have absent (l) : j ≠ tag l := fun e => miss (e.symm ▸ (f l).1.property)
  obtain ⟨r,rs,Y,v,_,seen,h⟩ := (F.lists big (sq.trans qp)).groups_dense ch j tag absent s le_rfl
  refine ⟨r,rs.trans sq,Y,?_⟩
  simp only [all_at]
  intro b u w edge n m k l
  have t : (v (b,n) l).1 = (f l).1 := F.tags r (rs.trans (sq.trans qp))
    _ _ _ _ _ (seen _ _) (Value.down _ rs (read _))
  have free := force_free (fun z hz => h z hz b u w edge n m k l)
  change (freeAt (f l).1.val _ _ _).atCond _ at free
  rw [← t] at free
  apply le_cone.mp
  unfold cross
  refine le_iSup_of_le (v (b,n) l) (le_iSup_of_le (v (u,m) l)
    (le_iSup_of_le (v (w,k) l) (le_cone.mpr ?_)))
  exact ⟨seen _ _,seen _ _,seen _ _,free⟩

end Petals

theorem forcing (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    #(SplitOrder B) ≤ ℵ_ 2 ∧ ShortClosed ℵ₁ (SplitOrder B) ∧
    PairKnaster (ℵ_ 2) (SplitOrder B) ∧
    ∀ (I L : Type) [Countable L] (p : SplitOrder B) (F : Petals I L p),
      ℵ₁ < #I → ∀ j ∉ B, (F.supplied j).atCond p :=
  ⟨Size.splitting B ch,A.shortClosed,A.pairKnaster ch,
    fun _ _ _ _ F big _ missing => F.groups ch big missing⟩

end Continuum.A
end
