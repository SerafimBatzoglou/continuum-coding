import OmegaAD.Limit

/-! The recursion uses only earlier rules. The raw condition witnessing
a negative Boolean decision at coordinate i must belong to that prefix. -/
noncomputable section
namespace OmegaAD.FS
open Continuum Forcing Selection Set Cardinal Tree Value
variable {S : Rules} {A : Set J} {i : J} {R : Type} [Preorder R]

abbrev Before (S : Rules) (i : J) := Stage (prior S i) (Iio i)

def earlier (p : Stage S (Iio i)) : Before S i :=
  ⟨p.val,p.property.1.change (fun _ m => prior_eq (p.property.2 m)),p.property.2⟩

def forget (p : Before S i) : Stage S (Iio i) :=
  ⟨p.val,p.property.1.change (fun _ m => (prior_eq (p.property.2 m)).symm),p.property.2⟩

theorem before_cc (h : ChainCondition ℵ₁ (Stage S (Iio i) × R)) :
    ChainCondition ℵ₁ (Before S i × R) := by
  intro f
  obtain ⟨a,b,n,⟨w,z⟩,l,m⟩ := h (fun j => (forget (f j).1,(f j).2))
  exact ⟨a,b,n,(earlier w,z),⟨l.1,l.2⟩,⟨m.1,m.2⟩⟩

def toBefore (S : Rules) (sub : Iio i ⊆ A) : Projection (Stage S A) (Before S i) where
  proj p := earlier ((project S sub (IsLowerSet.Iio _)).proj p)
  mono _ _ h := cut_mono h _
  lift p r h := by
    obtain ⟨t,k,v⟩ := (project S sub (IsLowerSet.Iio _)).lift p (forget r) h
    exact ⟨t,k,v⟩

abbrev Next := ∀ (i : J) (U : Rules), Tree.Rel (Stage U (Iio i))

def allow (N : Next) (i : J) (U : Rules) (x y : Node) :=
  Subtype.val '' {p : Stage U (Iio i) | ((edge (N i U) x y)ᶜ).atCond p}

def Planned (N : Next) (S : Rules) := ∀ i : J, S i = allow N i (prior S i)

theorem plan (N : Next) : ∃ S, Planned N S := by
  let step (i : J) (f : ∀ j, j < i → Node → Node → Set Raw) :=
    allow N i (fun j => if h : j < i then f j h else fun _ _ => ∅)
  let S : Rules := (wellFounded_lt (α := J)).fix step
  refine ⟨S,?_⟩
  intro i
  change wellFounded_lt.fix step i = _
  rw [WellFounded.fix_eq]
  unfold step
  apply congrArg (allow N i)
  funext j
  by_cases h : j < i <;> simp [prior,h,S]
  rfl

variable {N : Next}

theorem allowed (h : Planned N S) (p : Stage S A) (sub : Iio i ⊆ A) :
    Allowed (N i (prior S i)) ((toBefore S sub).proj p) (block p.val i) := by
  intro x y k a b
  obtain ⟨r,m,d,l⟩ := p.property.1 i x y k a b
  rw [h i] at m
  obtain ⟨u,j,rfl⟩ := m
  exact Value.down _ (show (toBefore S sub).proj p ≤ u from cut_below d l) j

end OmegaAD.FS
