import OmegaAD.Compression

/-! Finite choices of target values. The first finite set can have
several ceilings for the same node. -/
noncomputable section
namespace OmegaAD.Spec
open Set
variable {X : Type}

abbrev Caps (X : Type) := Set (X × ℚ)

def Room (g : X → ℚ) (s : Caps X) := ∀ t ∈ s, g t.1 < t.2

structure Legal (g : X → ℚ) (s : Caps X) : Prop where
  finite : s.Finite
  unique : ∀ x u v, (x,u) ∈ s → (x,v) ∈ s → u = v
  room : Room g s

def domain (s : Caps X) := Prod.fst '' s

theorem initial (g : X → ℚ) (s : Caps X) (f : s.Finite) (b : Room g s) :
    ∃ t : Caps X, Legal g t ∧ ∀ x ∈ s, ∃ z < x.2, (x.1,z) ∈ t := by
  obtain ⟨ε,e,_,l⟩ := margin s f (fun x => x.2 - g x.1) (fun x k => sub_pos.mpr (b x k))
  let c (x : X) := g x + ε/2
  refine ⟨(fun a => (a,c a)) '' domain s,⟨(f.image _).image _,?_,?_⟩,?_⟩
  · rintro x u v ⟨a,_,h⟩ ⟨b,_,k⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    rfl
  · rintro _ ⟨a,_,rfl⟩
    change g a < c a
    unfold c
    linarith
  · intro t m
    refine ⟨c t.1,?_,⟨t.1,mem_image_of_mem _ m,rfl⟩⟩
    unfold c
    linarith only [l t m,e]

variable {g : X → ℚ} {s : Caps X}

theorem Legal.node (d : Legal g s) (x : X) :
    ∃ t, s ⊆ t ∧ Legal g t ∧ x ∈ domain t := by
  by_cases h : x ∈ domain s
  · exact ⟨s,subset_rfl,d,h⟩
  let r := g x + 1
  refine ⟨insert (x,r) s,subset_insert ..,⟨d.finite.insert _,?_,?_⟩,⟨(x,r),mem_insert ..,rfl⟩⟩
  · rintro a u v (l|l) (k|k)
    · exact (Prod.mk.inj (l.trans k.symm)).2
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
      exact (h ⟨_,k,rfl⟩).elim
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
      exact (h ⟨_,l,rfl⟩).elim
    · exact d.unique _ _ _ l k
  · rintro t (rfl|m)
    · exact lt_add_one _
    exact d.room t m

def Holds (s : Caps X) (w : Word X) := ∀ i, ∃ z < w.price i, (w.node i,z) ∈ s

theorem Legal.word (d : Legal g s) {w : Word X} (inj : Function.Injective w.node)
    (a : w.Avoids (domain s)) (h : w.Above g) :
    ∃ t, s ⊆ t ∧ Legal g t ∧ Holds t w := by
  let u (i) := (g (w.node i) + w.price i)/2
  let f (i) := (w.node i,u i)
  refine ⟨s ∪ range f,subset_union_left,⟨d.finite.union (finite_range f),?_,?_⟩,?_⟩
  · rintro x y z (m|⟨i,k⟩) (n|⟨j,l⟩)
    · exact d.unique _ _ _ m n
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
      exact (a j ⟨_,m,rfl⟩).elim
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
      exact (a i ⟨_,n,rfl⟩).elim
    · obtain rfl := inj ((Prod.mk.inj k).1.trans (Prod.mk.inj l).1.symm)
      exact (Prod.mk.inj (k.symm.trans l)).2
  · rintro t (m|⟨i,rfl⟩)
    · exact d.room _ m
    · change g (w.node i) < u i
      unfold u
      linarith only [h i]
  · intro i
    exact ⟨u i,by unfold u; linarith only [h i],Or.inr ⟨i,rfl⟩⟩

end OmegaAD.Spec
