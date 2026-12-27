import OmegaAD.Schedule

/-! Each actual final relation is the complete Boolean pullback of
one of the scheduled earlier relations. A raw entry of the book is
read as a requirement to extend the prescribed finite assignment. -/
noncomputable section
namespace OmegaAD.FS
open Continuum Selection Set Cardinal Tree Value BooleanTest
variable {S : Rules} {i : J}

def decode (S : Rules) (A : Set J) (u : Entry) : Value (Stage S A) :=
  close fun p => ∃ x ∈ u.val, p.val ≤ x

theorem record (cc : ChainCondition ℵ₁ (Final S)) (v : Value (Final S)) :
    ∃ u, decode S univ u = v := by
  obtain ⟨s,sub,anti,pred⟩ := antichain {p | v.atCond p}
  refine ⟨⟨Subtype.val '' s,mk_image_le.trans (cc.thin anti).le⟩,?_⟩
  apply Value.ext
  intro p
  constructor
  · intro h
    apply v.regular
    intro r l
    obtain ⟨q,k,_,⟨x,m,rfl⟩,t⟩ := h r l
    exact ⟨q,k,v.down (show q ≤ x from t) (sub m)⟩
  · intro h r l
    obtain ⟨x,m,q,k,t⟩ := pred r (v.down l h)
    exact ⟨q,k,x.val,⟨x,m,rfl⟩,t⟩

theorem pull_decode {u : Entry} (h : ∀ x ∈ u.val, dom x ⊆ Iio i) :
    pull (restrictTo S i) (decode (prior S i) (Iio i) u) = decode S univ u := by
  let π := restrictTo S i
  apply Value.ext
  intro p
  constructor
  · intro g q k
    obtain ⟨r,l,x,m,t⟩ := g _ (π.mono k)
    obtain ⟨w,a,b⟩ := π.lift q r l
    have d : cut w.val (Iio i) ≤ r.val := b
    exact ⟨w,a,x,m,(cut_le w.val (Iio i)).trans (d.trans t)⟩
  · intro g q k
    obtain ⟨r,l,t⟩ := π.lift p q k
    obtain ⟨w,a,x,m,b⟩ := g r l
    exact ⟨_,(π.mono a).trans t,x,m,cut_below (h x m) b⟩

def list (book : J → Book) : Next :=
  fun i U a x b y => decode U (Iio i) (book i ((a,x),(b,y)))

theorem scheduled {book : J → Book} (co : Cofinal book) (cc : ChainCondition ℵ₁ (Final S))
    (R : Tree.Rel (Final S)) :
    ∃ i : J, R = liftRel (restrictTo S i) (list book i (prior S i)) := by
  choose w hw using fun z : Address => record cc (edge R z.1 z.2)
  obtain ⟨j,h⟩ := book_bound w
  obtain ⟨i,l,k⟩ := co w j
  refine ⟨i,?_⟩
  funext a x b y
  unfold list liftRel
  rw [k,pull_decode (fun p m => (h _ p m).trans (Iio_subset_Iio l))]
  exact (hw ((a,x),(b,y))).symm

end OmegaAD.FS
