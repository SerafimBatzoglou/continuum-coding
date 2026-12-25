module

public import Continuum.GroupNames
public import Continuum.Adjustment

/-! # Missing-tag groups with both index and position sets named

Index membership may vary on every cone. An arbitrary countable
position set can be listed without repetitions on a subset of ℕ,
including the empty subset. Only this subset is decided in advance.
-/

@[expose] public section
noncomputable section
namespace Continuum.A
open Cardinal Set Tags Value Presentation
variable {B : Set Mu} {p : SplitOrder B}

structure Rows (p : SplitOrder B) where
  indices : Kappa → Value (SplitOrder B)
  positions : ℕ → Value (SplitOrder B)
  read : Kappa → ℕ → VertexSet B → Value (SplitOrder B)
  unbounded : ∀ a, (⨆ i : Ici a, indices i.val).atCond p
  total : ∀ q ≤ p, ∀ i l, (indices i).atCond q → (positions l).atCond q →
    (⨆ v, read i l v).atCond q
  disjoint : ∀ q ≤ p, ∀ i k l m v, (indices i).atCond q → (indices k).atCond q →
    (positions l).atCond q → (positions m).atCond q → (read i l v).atCond q →
    (read k m v).atCond q → i = k ∧ l = m
  tags : ∀ q ≤ p, ∀ i k l v w, (indices i).atCond q → (indices k).atCond q →
    (positions l).atCond q → (read i l v).atCond q → (read k l w).atCond q → v.1 = w.1

namespace Rows
variable (F : Rows p)

theorem escape {q : SplitOrder B} (l : q ≤ p) (t : Set Kappa) (sz : #t ≤ ℵ₁) :
    ∃ r ≤ q, ∃ i ∉ t, (F.indices i).atCond r := by
  have sm : #t < ℵ_ 2 := by rw [← succ_mu]; exact Order.lt_succ_iff.mpr sz
  obtain ⟨a,h⟩ := regular_kappa.strict_bound sm (fun i => i.val)
  obtain ⟨r,k,i,m⟩ := (some_at ..).mp (F.unbounded a) q l
  exact ⟨r,k,i.val,fun hi => (h ⟨i,hi⟩).not_ge i.property,m⟩

def lists (q : SplitOrder B) (l : q ≤ p) (s : Set ℕ)
    (seen : ∀ n ∈ s, (F.positions n).atCond q) : Lists Kappa s (VertexSet B) q where
  member i r := (F.indices i).atCond r
  read i j v r := (F.read i j.val v).atCond r
  mem_mono _ _ _ le := Value.down _ le
  read_mono _ _ _ _ _ le := Value.down _ le
  escape _ h := F.escape (h.trans l)
  dense i r h m j := (some_at ..).mp (F.total r (h.trans l) i j.val m
    (Value.down _ h (seen _ j.property))) r le_rfl
  distinct r h i k hi hk a b v u w := by
    have t := F.disjoint r (h.trans l) i k _ _ v hi hk
      (Value.down _ h (seen _ a.property)) (Value.down _ h (seen _ b.property)) u w
    exact ⟨t.1,Subtype.ext t.2⟩

def cross (i k m : Kappa) (l : ℕ) : Value (SplitOrder B) :=
  ⨆ a, ⨆ b, ⨆ c, F.read i l a ⊓ (F.read k l b ⊓ (F.read m l c ⊓ freeAt a.1.val a b c))

def supplied (j : Mu) : Value (SplitOrder B) :=
  ⨆ Y : (Slot j × ℕ) ↪ Kappa, (⨅ a, F.indices (Y a)) ⊓
    ⨅ b, ⨅ u, ⨅ w, ⨅ _ : K (rep j) b u w, ⨅ n, ⨅ m, ⨅ k, ⨅ l,
      ((F.positions l)ᶜ ⊔ F.cross (Y (b,n)) (Y (u,m)) (Y (w,k)) l)

theorem groups (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) {j : Mu} (miss : j ∉ B) :
    (F.supplied j).atCond p := by
  apply (some_at ..).mpr
  intro q qp
  obtain ⟨s,sq,L,pos⟩ := Preparation.decide_subset regular_mu A.shortClosed
    (mk_nat.trans_lt aleph0_lt_aleph_one) F.positions q
  have seen (n) (hn : n ∈ L) := (pos n s le_rfl).mpr hn
  let D := F.lists s (sq.trans qp) L seen
  obtain ⟨a⟩ := mk_ne_zero_iff.mp
    ((aleph0_pos.trans aleph0_lt_aleph_one).trans (D.large le_rfl)).ne'
  obtain ⟨t,ts,ma⟩ := a.property
  obtain ⟨u,ut,f,hf⟩ := decide_list t (D.read a.val)
    (D.read_mono a.val) (fun v vt => D.dense _ v (vt.trans ts)
      (D.mem_mono _ t v vt ma))
  let tag := fun l => (f l).1.val
  have absent (l) : j ≠ tag l := fun e => miss (e.symm ▸ (f l).1.property)
  obtain ⟨r,ru,Y,v,mem,read,h⟩ := D.groups_dense ch j tag absent u (ut.trans ts)
  have rs := ru.trans (ut.trans ts)
  refine ⟨r,rs.trans sq,Y,(all_at ..).mpr mem,?_⟩
  simp only [all_at,imp_at]
  intro b b₁ b₂ edge n m k l w wr hl
  let i : L := ⟨l,(pos l w (wr.trans rs)).mp hl⟩
  have eq : (v (b,n) i).1 = (f i).1 := F.tags r (rs.trans (sq.trans qp)) _ _ _ _ _
    (mem (b,n)) (D.mem_mono _ t r (ru.trans ut) ma) (Value.down _ rs (seen l i.property))
    (read (b,n) i) (D.read_mono a.val i (f i) u r ru (hf i))
  have free := force_free (fun z hz => h z hz b b₁ b₂ edge n m k i)
  change (freeAt (f i).1.val _ _ _).atCond _ at free
  rw [← eq] at free
  apply Value.down _ wr
  apply le_cone.mp
  unfold cross
  refine le_iSup_of_le (v (b,n) i) (le_iSup_of_le (v (b₁,m) i)
    (le_iSup_of_le (v (b₂,k) i) (le_cone.mpr ?_)))
  exact ⟨read (b,n) i,read (b₁,m) i,read (b₂,k) i,free⟩

/-- The full-index instance of the interpreted group lemma is enough
for any large chart, including charts with no petal positions. -/
theorem supplies_of_reindexed {j : Mu} {z : VertexSet B → Mu → Mu}
    (groups : ∀ (L : Set ℕ) (v : Kappa × ↥L ↪ VertexSet B),
      (∀ i k l, (v (i,l)).1 = (v (k,l)).1) →
      ∃ Y : (Slot j × ℕ) ↪ Kappa, ∀ b b₁ b₂, K (rep j) b b₁ b₂ →
        ∀ n m k l, Free (G (v (Y (b,n),l)).1.val) z
          (v (Y (b,n),l)) (v (Y (b₁,m),l)) (v (Y (b₂,k),l))) :
    Exclusion.Supplies j (Iteration.tag B) z := by
  intro J C big tags
  have size : #Kappa ≤ #J := by
    rw [show #Kappa = ℵ_ 2 from mk_ord_toType _,← succ_mu]
    exact Order.succ_le_iff.mpr big
  obtain ⟨e⟩ := (le_def _ _).mp size
  obtain ⟨a⟩ := (le_def _ _).mp (show #C.L ≤ #ℕ by rw [mk_nat]; exact mk_le_aleph0)
  let u := Equiv.ofInjective a a.injective
  let v : Kappa × ↥(range a) ↪ VertexSet B :=
    ((e.prodMap u.symm.toEmbedding).trans (Function.Embedding.inr)).trans C.coord
  obtain ⟨Y,f⟩ := groups _ v (fun i k l => Subtype.ext (tags (e i) (e k) (u.symm l)))
  refine ⟨Y.trans e,?_⟩
  intro b b₁ b₂ edge n m k l
  have t := f b b₁ b₂ edge n m k (u l)
  change Free (G (C.list (e (Y (b,n))) (u.symm (u l))).1.val) z
    (C.list (e (Y (b,n))) (u.symm (u l))) (C.list (e (Y (b₁,m))) (u.symm (u l)))
    (C.list (e (Y (b₂,k))) (u.symm (u l))) at t
  rw [u.symm_apply_apply] at t
  exact t

end Continuum.A.Rows
end
