import OmegaAD.Plan

noncomputable section
namespace OmegaAD.FS
open Continuum Forcing Selection Set Cardinal Tree Value
variable {S : Rules} {i j : J} {N : Next} {R : Type} [Preorder R]

def add (p : Before S i) (f : Piece) : Raw where
  val z := if z.1 = i then f.val z.2 else p.val.val z
  fin := ((f.fin.image (Prod.mk i)).union p.val.fin).subset (by
    rintro ⟨j,x⟩ m
    by_cases h : j = i
    · subst j
      exact Or.inl ⟨x,by simpa using m,rfl⟩
    · exact Or.inr (by simpa [h] using m))

theorem added (p : Before S i) (f : Piece) (x : Node) :
    (add p f).val (i,x) = f.val x := by simp [add]

theorem old (p : Before S i) (f : Piece) (h : j ≠ i) (x : Node) :
    (add p f).val (j,x) = p.val.val (j,x) := by simp [add,h]

theorem below (p : Before S i) (f : Piece) : add p f ≤ p.val := by
  rintro ⟨j,x⟩ m
  exact old p f (ne_of_lt (show j < i from p.property.2 ⟨_,m,rfl⟩)) x

def extend (h : Planned N S) (p : Before S i) (f : Piece)
    (ok : Allowed (N i (prior S i)) p f) : Stage S (Iic i) := by
  refine ⟨add p f,?_,?_⟩
  · intro j x y k a b
    by_cases e : j = i
    · subst j
      rw [added] at a b
      refine ⟨p.val,?_,p.property.2,below p f⟩
      rw [h]
      exact ⟨p,ok x y k a b,rfl⟩
    · rw [old p f e] at a b
      exact extend_valid (forget p).property.1 (below p f) a b
  · rintro _ ⟨⟨j,x⟩,m,rfl⟩
    by_cases e : j = i
    · exact e.le
    · have u : (j,x) ∈ p.val.supp := fun t => m ((old p f e x).trans t)
      exact le_of_lt (show j < i from p.property.2 ⟨_,u,rfl⟩)

theorem add_le {p : Before S i} {f : Piece} {q : Stage S (Iic i)}
    (l : p.val ≤ cut q.val (Iio i)) (k : f ≤ block q.val i) : add p f ≤ q.val := by
  rintro ⟨j,x⟩ m
  by_cases e : j = i
  · subst j
    exact (added p f x).trans (k x m)
  · have b : j ∈ Iio i := lt_of_le_of_ne (q.property.2 ⟨_,m,rfl⟩) e
    have t := (Partial.restrict_iff (Prod.fst ⁻¹' Iio i) (p := q.val)).mpr ⟨m,b⟩
    exact (old p f e x).trans ((l _ t).trans ((cut_le q.val (Iio i)) _ t).symm)

theorem cc_succ (h : Planned N S) (cc : ChainCondition ℵ₁ (Before S i × R))
    (sp : Sparse (liftRel (first (Before S i) R) (N i (prior S i)))) :
    ChainCondition ℵ₁ (Stage S (Iic i) × R) := by
  intro t
  let π := toBefore S (Iio_subset_Iic_self (a := i))
  let g := fun k => (π.proj (t k).1,(t k).2)
  let f := fun k => block (t k).1.val i
  obtain ⟨a,b,n,⟨p,r⟩,l,m,e,u⟩ := Selection.compatible sp cc g f
    (fun k => allowed_first.mpr (allowed h (t k).1 Iio_subset_Iic_self))
  exact ⟨a,b,n,(extend h p _ (allowed_first.mp u),r),
    ⟨add_le l.1 (Partial.left _ _),l.2⟩,⟨add_le m.1 (Partial.right e),m.2⟩⟩

end OmegaAD.FS
