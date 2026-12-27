import SingularRelativeValues
/-! A two-step presentation for an initial forcing which can itself
change cardinals. All ordinal comparisons are relative to its extension. -/
noncomputable section
open scoped Flypitch bSet
namespace SingularProduct.Moving
open Continuum SmallName Internal Cardinal Value Singular.Factors
variable {P R : Type} [Preorder P] [Preorder R] [Nonempty R] {μ κ : Cardinal.{0}}
    (π : Projection P R) (e : P ↪ Continuum.Index μ)

structure RelativePresentation : Prop where
  base : Fol.all_forced_in ⊤ (_root_.V (Value R)) ZFC
  relative : Relative π
  truth : EqualValues π
  dense : DenseImage π
  nonempty : (⨆ x, x ∈ᴮ tail π e) = ⊤
  size : Internal.compare (tail π e) (SmallName.ground R μ.ord) = ⊤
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
  every : ∀ x q, (throughout π x).atCond q ↔
    ∀ s : Step π e, s.base ≤ q → ∃ p, embed π e p ≤ s ∧ x.atCond p

theorem present (d : DenseImage π) (r : Relative π) : RelativePresentation π e :=
  ⟨SmallName.models _,r,equality r,d,existsTail π e d,sizeTail π e,fun _ _ _ => typed π e,
    fun _ _ => Singular.Factors.refl π e,fun _ _ _ _ => Singular.Factors.trans π e,embed_inj π e,
    fun _ => rfl,embed_le π e,embed_compatible π e,embed_dense π e,hitStep π e⟩

def Factor (S : Scale κ) (T : Table κ) (d : Sep R) (w : Wiring κ R (Columns κ)) :=
  Result S T w ∧ ∃ label : Stage S T w ↪ Index (Order.succ κ),
    RelativePresentation (startProjection d S T w) label

theorem factor {T : Table κ} (L : Singular.LocalGround κ) (g : Sound T)
    (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀) (sm : #R < κ) (d : Sep R) :
    ∃ S : Scale κ, #R < S.width 0 ∧ ∃ w : Wiring κ R (Columns κ), Factor S T d w := by
  obtain ⟨S,b,w,r,t⟩ := everyBase L g s c sm
  obtain ⟨label⟩ := (Cardinal.le_def _ _).mp (r.size.trans_eq (mk_ord_toType _).symm)
  have hit : DenseImage (startProjection d S T w) := by
    intro q
    obtain ⟨p,l⟩ := r.onto d q
    exact ⟨p,l.le⟩
  exact ⟨S,b,w,r,label,present _ _ hit (t d)⟩

theorem smallForcings (L : Singular.LocalGround κ) (input : Published κ)
    (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀) :
    ∃ T : Table κ, Sound T ∧
      (∃ S : Scale κ, ∃ w : Wiring κ Unit (Columns κ), Result S T w ∧ Model (Stage S T w)) ∧
      ∀ R : Type, ∀ _ord : Preorder R, ∀ _non : Nonempty R, #R < κ →
        Relative (baseProjection R) ∧ EqualValues (baseProjection R) ∧
        (∀ x : Value R, ∃ y, BooleanTest.pull (baseProjection R) y = x) ∧
        ∃ _ne : Nonempty (Base R), ∃ S : Scale κ, #(Base R) < S.width 0 ∧
          ∃ w : Wiring κ (Base R) (Columns κ), Factor S T (separated R) w := by
  obtain ⟨T,g,u,_⟩ := uniform L input s c
  refine ⟨T,g,u,?_⟩
  intro R ord non size
  have b : Nonempty (Base R) := Nonempty.map (baseProjection R).proj non
  exact ⟨(sameBase R).1,(sameBase R).2,baseValues,b,
    factor L g s c ((baseSmall R).trans_lt size) (separated R)⟩

end SingularProduct.Moving
end
