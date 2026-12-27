import SingularRelativeOrdinals
/-! Identical Boolean values for surjections and cofinal maps, via the
actual embedding of the old forcing. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Set Value BooleanTest
variable {P Q : Type} [Preorder P] [Preorder Q]

namespace Bound
variable {I J Y : Type} {R : J → Y → Prop} {p q : P}

theorem weaken (l : q ≤ p) (h : Possible I R p) : Possible I R q := by
  obtain ⟨f,a,b⟩ := h
  exact ⟨f,⟨fun i => (⨆ y, f i y).down l (a.total i),
    fun r k => a.single r (k.trans l)⟩,fun j r k => b j r (k.trans l)⟩

theorem base_iff (p : P) :
    Possible I R p ↔ Possible I R ((baseProjection P).proj p) := by
  let π := baseProjection P
  refine ⟨?_,up π⟩
  rintro ⟨f,a,b⟩
  choose g d using fun i y => baseValues (f i y)
  have same (i : I) (y : Y) (q : P) : (f i y).atCond q ↔ (g i y).atCond (π.proj q) := by
    rw [← d i y]
    rfl
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i
    have eq : pull π (⨆ y, g i y) = ⨆ y, f i y := by
      rw [pull_join]
      exact iSup_congr (d i)
    change (pull π (⨆ y, g i y)).atCond p
    rw [eq]
    exact a.total i
  · intro v l i x y r s
    obtain ⟨u,k,t⟩ := π.lift p v l
    exact a.single _ k i x y ((same i x _).mpr ((g i x).down t r))
      ((same i y _).mpr ((g i y).down t s))
  · intro j v l
    obtain ⟨u,k,t⟩ := π.lift p v l
    obtain ⟨w,m,i,y,z,e⟩ := b j u k
    exact ⟨_,(π.mono m).trans t,i,y,(same i y _).mp z,e⟩

def has (I : Type) (R : J → Y → Prop) (P : Type) [Preorder P] :=
  close (Possible I R (P := P))

theorem pull_possible (π : Projection P Q)
    (e : ∀ p : P, Possible I R p ↔ Possible I R (π.proj p)) :
    has I R P = pull π (has I R Q) := by
  apply Value.ext
  intro p
  constructor
  · intro h q l
    obtain ⟨u,k,t⟩ := π.lift p q l
    obtain ⟨v,d,g⟩ := h u k
    exact ⟨_,(π.mono d).trans t,(e _).mp g⟩
  · intro h q l
    obtain ⟨u,k,t⟩ := h _ (π.mono l)
    obtain ⟨v,d,g⟩ := π.lift q u k
    exact ⟨_,d,(e _).mpr (weaken g t)⟩

def surjection (P : Type) [Preorder P] (α β : Ordinal.{0}) :=
  has α.ToType (Eq (α := β.ToType)) P
def cofinalMap (P : Type) [Preorder P] (α β : Ordinal.{0}) :=
  has α.ToType ((· ≤ ·) : β.ToType → β.ToType → Prop) P

end Bound
open _root_.SingularProduct.Moving.Bound

def EqualValues (π : Projection P Q) :=
  ∀ α β : Ordinal.{0}, surjection P α β = pull π (surjection Q α β) ∧
    cofinalMap P α β = pull π (cofinalMap Q α β)

theorem equality {π : Projection P Q} (r : Relative π) : EqualValues π :=
  fun α β => ⟨pull_possible π (fun p => (r α β p).1),
    pull_possible π (fun p => (r α β p).2)⟩

theorem sameBase (P : Type) [Preorder P] :
    Relative (baseProjection P) ∧ EqualValues (baseProjection P) := by
  have r : Relative (baseProjection P) := fun _ _ p => ⟨base_iff p,base_iff p⟩
  exact ⟨r,equality r⟩

end SingularProduct.Moving
end
