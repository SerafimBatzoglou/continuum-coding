import Continuum.InternalClauses
import Continuum.LastLayer

/-! # Using the club theorem inside the extension by the closed order -/

noncomputable section
namespace Continuum.StationaryName
open Cardinal Set Value BooleanTest Preparation
variable {κ : Cardinal.{0}} {P R S : Type} [Preorder P] [Preorder R] [Preorder S]
    {p q : P}

/-- No map on a shorter ordinal can be forced cofinal in κ. -/
def RegularIn (κ : Cardinal.{0}) (P : Type) [Preorder P] :=
  ∀ (α : Ordinal.{0}), α < κ.ord → ∀ p : P, ∀ f : α.ToType → Index κ → Value P,
    (∀ i, (⨆ j, f i j).atCond p) →
    (∀ q ≤ p, ∀ i j k, (f i j).atCond q → (f i k).atCond q → j = k) →
    ¬ ∀ j, (⨆ i, ⨆ k : Ici j, f i k.val).atCond p

theorem regular_in (reg : RegularHeight κ) (h : ClosurePoints κ P) : RegularIn κ P := by
  intro α lt p f _ single cofinal
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  let D (i : α.ToType) (_ j : Index κ) (q : P) := q ≤ p ∧ (f i j).atCond q
  obtain ⟨q,k,b,d,g⟩ := h _ ((mk_toType _).trans_lt (lt_ord.mp lt)) D (by
    rintro i _ j k q r x y ⟨s,l,m⟩
    exact single s (l.trans x.1) i j k (Value.down _ l x.2) (Value.down _ m y.2)) p o
  obtain ⟨r,l,i,m⟩ := (some_at ..).mp (cofinal b) q k
  obtain ⟨s,e,j,w⟩ := (some_at ..).mp m r le_rfl
  exact j.property.not_gt (g i o d _ s (e.trans l) ⟨e.trans (l.trans k),w⟩)

/-- Jech, Stationary Sets, Theorem 1.13(a), with the first forcing
as the ground of the quotient. A P-name gives the club subset
in that intermediate extension. The projection convention
is the order-local form of Eskew, Forcing and Large Cardinals, 1.21. -/
def Jech113aOver : Prop :=
  ∀ (κ : Cardinal.{0}), RegularHeight κ →
    ∀ (P R : Type) [Preorder P] [Preorder R] [Nonempty P] [Nonempty R],
    ∀ π : Projection R P, Function.Surjective π.proj → RegularIn κ P → π.QuotientCC κ →
    ∀ (c : Name κ R) (r : R), ClubAt c r →
      ∃ s ≤ r, ∃ d : Name κ P, ClubAt d (π.proj s) ∧
        ∀ i, ∀ t ≤ s, (d i).atCond (π.proj t) → (c i).atCond t

theorem tag_congr {Y Z : Name κ P} (h : ∀ i, Iteration.Final.Same p (Y i) (Z i)) :
    Iteration.Final.Same p (internalTag Y) (internalTag Z) := by
  intro q l
  constructor
  · intro m s k c a
    apply (some_at ..).mpr
    intro r d
    obtain ⟨t,e,i,v,u⟩ := (some_at ..).mp (m s k c a) r d
    exact ⟨t,e,i,(h i t (e.trans (d.trans (k.trans l)))).mp v,u⟩
  · intro m s k c a
    apply (some_at ..).mpr
    intro r d
    obtain ⟨t,e,i,v,u⟩ := (some_at ..).mp (m s k c a) r d
    exact ⟨t,e,i,(h i t (e.trans (d.trans (k.trans l)))).mpr v,u⟩



/-- Prefix stationarity is preserved. It is enough to bound the quotient
of the full order over P. The intermediate prefix may be arbitrary. -/
theorem prefix_tag [Nonempty P] [Nonempty S] (rule : Jech113aOver)
    (reg : RegularHeight κ) (h : ClosurePoints κ P) (π : Projection S P)
    (onto : Function.Surjective π.proj) (cc : π.QuotientCC κ)
    (σ : Projection S R) (δ : Projection R P) (comm : ∀ x, π.proj x = δ.proj (σ.proj x))
    (Y : Name κ R) :
    pull σ (internalTag Y) = internalTag (fun i => pull σ (Y i)) := by
  apply Value.ext
  intro x
  constructor
  · intro m r l c g
    apply (some_at ..).mpr
    intro s k
    obtain ⟨z,e,d,a,sub⟩ := rule κ reg P S π onto (regular_in reg h) cc c s (g.down k)
    rw [comm] at a
    have meet := m (σ.proj z) (σ.mono (e.trans (k.trans l))) _ (Table.lift_club δ a)
    obtain ⟨y,f,i,u,v⟩ := (some_at ..).mp meet _ le_rfl
    obtain ⟨w,o,b⟩ := σ.lift z y f
    refine ⟨w,o.trans e,i,(Y i).down b u,sub i w o ?_⟩
    rw [comm]
    exact Value.down _ (δ.mono b) v
  · intro m y l c g
    apply (some_at ..).mpr
    intro z k
    obtain ⟨s,d,e⟩ := σ.lift _ _ (k.trans l)
    have meet := m s d _ (Table.lift_club σ (g.down (e.trans k)))
    obtain ⟨w,o,i,u,v⟩ := (some_at ..).mp meet _ le_rfl
    exact ⟨_,(σ.mono o).trans e,i,u,v⟩

end Continuum.StationaryName
end
