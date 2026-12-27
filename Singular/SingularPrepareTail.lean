import SingularPrepareValues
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
variable {R : J → Y → Prop}

open First (Ceiling FirstLimit step band)
variable {j : ℕ} {δ : Ordinal.{0}}

open SingularProduct.Moving
open SmallName Internal Singular.Factors
variable {Q D : Type} [Preorder Q] [Preorder D]

section
variable [Nonempty P] (π : Projection D P) (e : D ↪ Ix μ)
structure DenseQuotient : Prop where
  base : Fol.all_forced_in ⊤ (_root_.V (Value P)) ZFC
  dense : DenseImage π
  nonempty : (⨆ x, x ∈ᴮ tail π e) = ⊤
  size : Internal.compare (tail π e) (SmallName.ground P μ.ord) = ⊤
  typed : ∀ x y q, (leName π e x y).atCond q →
    (x ∈ᴮ tail π e).atCond q ∧ (y ∈ᴮ tail π e).atCond q
  refl : ∀ x q, (x ∈ᴮ tail π e).atCond q → (leName π e x x).atCond q
  trans : ∀ x y z q, (leName π e x y).atCond q → (leName π e y z).atCond q →
    (leName π e x z).atCond q
  injective : Function.Injective (embed π e)
  first : ∀ p, (embed π e p).base = π.proj p
  order : ∀ a b, embed π e a ≤ embed π e b ↔ a ≤ b
  compat : ∀ a b, (∃ s : Singular.Factors.Step π e, s ≤ embed π e a ∧ s ≤ embed π e b) ↔ Compatible a b
  covers : ∀ s : Singular.Factors.Step π e, ∃ p, embed π e p ≤ s
  every : ∀ x q, (throughout π x).atCond q ↔
    ∀ s : Singular.Factors.Step π e, s.base ≤ q → ∃ p, embed π e p ≤ s ∧ x.atCond p

theorem quotient (d : DenseImage π) : DenseQuotient π e :=
  ⟨SmallName.models _,d,existsTail π e d,sizeTail π e,fun _ _ _ => typed π e,
    fun _ _ => Singular.Factors.refl π e,fun _ _ _ _ => Singular.Factors.trans π e,embed_inj π e,
    fun _ => rfl,embed_le π e,embed_compatible π e,embed_dense π e,hitStep π e⟩


end

def Tail (ν Δ μ : Cardinal.{0}) [Nonempty Q] (π : Projection P Q) :=
  Function.Surjective π.proj ∧ Calculus ν Δ π ∧ Values ν Δ π ∧
  ∃ e : P ↪ Ix μ, DenseQuotient π e

theorem tailOf [Nonempty Q] {π : Projection P Q} (s : #P ≤ μ)
    (d : Function.Surjective π.proj) (h : Calculus ν Δ π) : Tail ν Δ μ π := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (s.trans_eq (mk_ord_toType _).symm)
  refine ⟨d,h,values h,e,quotient _ _ ?_⟩
  intro q
  obtain ⟨p,rfl⟩ := d q
  exact ⟨_,le_rfl⟩

theorem rungsBase (h : ∀ p : P, Rungs p j ν) (x : Base P) : Rungs x j ν := by
  obtain ⟨_,p,rfl⟩ := x
  suffices localR : ∀ i b, Rungs p i b → Rungs ((baseProjection P).proj p) i b from localR j ν (h p)
  intro i
  induction i with
  | zero => exact fun _ r => r
  | succ i ih =>
    rintro a ⟨b,u,t⟩
    refine ⟨b,ih b u,t.lt,fun _ k l => (base_iff p).mp (t.lower _ k l),?_⟩
    intro y k o
    obtain ⟨r,l,d⟩ := (baseProjection P).lift p y k
    exact t.stop _ l ((base_iff r).mpr (weaken d o))

theorem rungsUp {π : Projection D P} (r : Relative π) {x : D}
    (h : Rungs (π.proj x) j ν) : Rungs x j ν := by
  induction j generalizing ν with
  | zero => exact h
  | succ j ih =>
    obtain ⟨b,u,t⟩ := h
    exact ⟨b,ih u,t.lt,fun _ k l => up π (t.lower _ k l),
      fun v l o => t.stop _ (π.mono l) ((r _ _ v).1.mp o)⟩

end Singular.Wide.Prepare
end
