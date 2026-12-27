import SingularView
noncomputable section
namespace SingularProduct.Moving.Book
open Continuum Cardinal Set ContinuumChoice BooleanTest
variable {κ : Cardinal.{0}} {P R : Type} [Preorder P] [Preorder R]
    {T : Table κ} {s : κ.IsSingular} (π : Projection P R) (A : Book κ R)

def lift : Book κ P where
  bit z := pull π (A.bit z)
  absent i := pull π (A.absent i)
  cell i k y := pull π (A.cell i k y)

theorem sideAt {i : Page κ} {b : Bool} {p : P} :
    ((A.lift π).side s i b).atCond p ↔ (A.side s i b).atCond (π.proj p) := by
  cases b
  · constructor
    · intro d q l v
      obtain ⟨r,k,e⟩ := π.lift p q l
      exact d r k ((A.bit _).down e v)
    exact fun d q l v => d _ (π.mono l) v
  · rfl

theorem valid_iff (p : P) :
    (A.lift π).Valid s T p ↔ A.Valid s T (π.proj p) := by
  constructor
  · intro v
    constructor
    · intro d h q l
      obtain ⟨r,k,u⟩ := π.lift p q l
      obtain ⟨t,e,a⟩ := v.cofinal d h r k
      exact ⟨_,(π.mono e).trans u,a⟩
    · intro i j q l
      obtain ⟨r,k,u⟩ := π.lift p q l
      obtain ⟨t,e,a⟩ := v.total i j r k
      exact ⟨_,(π.mono e).trans u,a⟩
    · intro i j a q l d e
      obtain ⟨r,k,u⟩ := π.lift p q l
      exact v.apart i j a r k ((A.absent i).down u d) (down (A := A) u e)
    · intro i j q l d e
      obtain ⟨r,k,u⟩ := π.lift p q l
      exact v.chain i j r k (down (A := A) u d) (down (A := A) u e)
    · intro i k y j z b q l f d e
      obtain ⟨r,u,w⟩ := π.lift p q l
      exact v.pair i k y j z b r u ((sideAt π A).mpr ((A.side s i b).down w f))
        ((A.cell i k y).down w d) ((A.cell i j z).down w e)
  · intro v
    constructor
    · intro d h q l
      obtain ⟨r,k,i,a,e⟩ := v.cofinal d h _ (π.mono l)
      obtain ⟨t,u,w⟩ := π.lift q r k
      exact ⟨t,u,i,a,down (A := A) w e⟩
    · intro i j q l
      obtain ⟨r,k,a⟩ := v.total i j _ (π.mono l)
      obtain ⟨t,u,w⟩ := π.lift q r k
      refine ⟨t,u,?_⟩
      rcases a with x|⟨y,x⟩
      · exact Or.inl ((A.absent i).down w x)
      exact Or.inr ⟨y,(A.cell i j y).down w x⟩
    · exact fun i j a _ l => v.apart i j a _ (π.mono l)
    · exact fun i j _ l => v.chain i j _ (π.mono l)
    · exact fun i k y j z b _ l f => v.pair i k y j z b _ (π.mono l) ((sideAt π A).mp f)

variable (C : Book κ P)

def small : Book κ (View C.fields) where
  bit z := View.read (x := C.bit z) (into_hull (Or.inl (Or.inl ⟨z,rfl⟩)))
  absent i := View.read (x := C.absent i) (into_hull (Or.inl (Or.inr ⟨i,rfl⟩)))
  cell i k y := View.read (x := C.cell i k y) (into_hull (Or.inr ⟨i,k,y,rfl⟩))

theorem lift_small : C.small.lift (View.project C.fields) = C := by
  cases C
  rfl

theorem small_valid {q : View C.fields} :
    C.small.Valid s T q ↔ C.Valid s T q.out := by
  have h := valid_iff (s := s) (T := T) (View.project C.fields) C.small q.out
  rw [lift_small] at h
  exact h.symm

theorem inside {U : Set (Value P)} (B : Book κ (View U)) :
    (B.lift (View.project U)).internal (hull U) := by
  rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,k,y,rfl⟩) <;> exact View.inside _

end SingularProduct.Moving.Book
end
