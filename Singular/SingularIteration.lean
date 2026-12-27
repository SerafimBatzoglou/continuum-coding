import SingularQuotient
/-! The full two-step order on arbitrary second-coordinate names has a
set-sized dense presentation, with the projection as its first coordinate. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Factors
open Continuum SmallName Internal Cardinal Value SingularProduct
variable {P R : Type} [Preorder P] [Preorder R] [Nonempty R] {μ : Cardinal.{0}}
  (π : Projection P R) (e : P ↪ Continuum.Index μ)

structure Step where
  base : R
  val : Obj R
  mem : (val ∈ᴮ tail π e).atCond base

instance : Preorder (Step π e) where
  le x y := x.base ≤ y.base ∧ (leName π e x.val y.val).atCond x.base
  le_refl x := ⟨le_rfl,refl π e x.mem⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,trans π e h.2 (Value.down _ h.1 k.2)⟩

def embed (p : P) : Step π e := ⟨π.proj p, point e R p, belongs π e le_rfl⟩

theorem embed_le (a b : P) : embed π e a ≤ embed π e b ↔ a ≤ b :=
  ⟨fun h => reflects π e h.2,fun h => ⟨π.mono h,edge π e le_rfl h⟩⟩

theorem embed_inj : Function.Injective (embed π e) := by
  intro p q h
  have t : point e R p = point e R q := congrArg Step.val h
  apply label e (q := π.proj p)
  rw [t]
  exact eq_refl _ _

theorem embed_dense (s : Step π e) : ∃ p, embed π e p ≤ s := by
  obtain ⟨r,l,a,k,t⟩ := member π e s.mem s.base le_rfl
  obtain ⟨p,j,i⟩ := π.lift a r k
  refine ⟨p,i.trans l,?_⟩
  have w := edge π e (q := π.proj p) le_rfl j
  exact mem_subst (pair_of_eq (eq_refl _ _) (eq_flip (Value.down _ i t))) (eq_refl _ _) w

theorem embed_compatible (a b : P) :
    (∃ s : Step π e, s ≤ embed π e a ∧ s ≤ embed π e b) ↔ Compatible a b := by
  constructor
  · rintro ⟨s,h,k⟩
    obtain ⟨p,l⟩ := embed_dense π e s
    exact ⟨p,(embed_le π e ..).mp (l.trans h),(embed_le π e ..).mp (l.trans k)⟩
  · rintro ⟨p,h,k⟩
    exact ⟨_,(embed_le π e ..).mpr h,(embed_le π e ..).mpr k⟩

structure Presentation : Prop where
  base : Model R
  dense : DenseImage π
  nonempty : (⨆ x, x ∈ᴮ tail π e) = ⊤
  size : Internal.compare (tail π e) (ground R μ.ord) = ⊤
  typed : ∀ x y q, (leName π e x y).atCond q →
    (x ∈ᴮ tail π e).atCond q ∧ (y ∈ᴮ tail π e).atCond q
  refl : ∀ x q, (x ∈ᴮ tail π e).atCond q → (leName π e x x).atCond q
  trans : ∀ x y z q, (leName π e x y).atCond q → (leName π e y z).atCond q →
    (leName π e x z).atCond q
  injective : Function.Injective (embed π e)
  first : ∀ p, (embed π e p).base = π.proj p
  order : ∀ a b, embed π e a ≤ embed π e b ↔ a ≤ b
  compat : ∀ a b, (∃ s : Step π e, s ≤ embed π e a ∧ s ≤ embed π e b) ↔ Compatible a b
  covers : ∀ s : Step π e, ∃ p, embed π e p ≤ s

theorem presentation [Nonempty P] (d : DenseImage π) (h : AllReg P) : Presentation π e :=
  ⟨baseModel d h,d,existsTail π e d,sizeTail π e,fun _ _ _ => typed π e,
    fun _ _ => refl π e,fun _ _ _ _ => trans π e,embed_inj π e,
    fun _ => rfl,embed_le π e,embed_compatible π e,embed_dense π e⟩

end Singular.Factors
end
