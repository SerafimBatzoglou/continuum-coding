module

public import Continuum.TreeIteration

/-! # Numbered levels of an actual normal tree of height ω₁ -/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Cardinal LevelTree

/-- Use max so that all indices are defined even below the first infinite
level. Above that level the parameter is the level itself. -/
def firstLevel : Mu :=
  Index.ofOrd Ordinal.omega0 (Cardinal.lt_ord.mpr (by
    rw [Ordinal.card_omega0]
    exact aleph0_lt_aleph_one))

structure Numbered (L : LevelTree ℵ₁) where
  normal : L.Normal
  enum : ∀ i : Mu, firstLevel ≤ i → ℕ ≃ ↥(L.level i)

namespace Numbered
variable {L : LevelTree ℵ₁} (e : Numbered L)

def of_count (norm : L.Normal) (size : ∀ i, firstLevel ≤ i → #(L.level i) = ℵ₀) :
    Numbered L where
  normal := norm
  enum i hi := Classical.choice (Cardinal.eq.mp (mk_nat.trans (size i hi).symm))

def atLevel (γ : Mu) := e.enum (max firstLevel γ) (le_max_left _ _)

def node (x : Point) : L.Node :=
  ⟨(e.atLevel x.1 x.2).val,max firstLevel x.1,(e.atLevel x.1 x.2).property⟩

theorem index {γ : Mu} {x : L.Node} (h : x.height = max firstLevel γ) :
    ∃ n, e.node (γ,n) = x := by
  let y : ↥(L.level (max firstLevel γ)) := ⟨x.val,h ▸ x.mem⟩
  obtain ⟨n,hn⟩ := (e.atLevel γ).surjective y
  exact ⟨n,Node.ext (congrArg Subtype.val hn)⟩

theorem cofinal (x : L.Node) : ∃ y : Point, e.node y ≤ x := by
  obtain ⟨z,l,h⟩ := e.normal.dense x firstLevel
  obtain ⟨n,hn⟩ := e.index (γ := z.height) (x := z) (max_eq_right h).symm
  exact ⟨(z.height,n),hn.le.trans l⟩

theorem above (x : Point) (γ : Mu) (h : x.1 ≤ γ) : ∃ n, e.node (γ,n) ≤ e.node x := by
  have l : (e.node x).height ≤ max firstLevel γ := max_le_max le_rfl h
  rcases l.eq_or_lt with eq|lt
  · obtain ⟨n,hn⟩ := e.index eq
    exact ⟨n,hn.le⟩
  obtain ⟨z,zx,hz⟩ := e.normal _ _ lt
  obtain ⟨n,hn⟩ := e.index hz
  exact ⟨n,hn.le.trans zx⟩

theorem below (x : Point) (γ : Mu) (h : γ ≤ x.1) : ∃ n, e.node x ≤ e.node (γ,n) := by
  obtain ⟨y,hy,l⟩ := (e.node x).project (i := max firstLevel γ) (max_le_max le_rfl h)
  obtain ⟨n,hn⟩ := e.index hy
  exact ⟨n,l.trans_eq hn.symm⟩

def ground (P : Type) [Preorder P] : Tree P where
  rel x y := Value.const P (e.node x ≤ e.node y)
  refl _ _ := le_rfl
  trans h k := le_trans h k
  unique {p x γ n m} h k := by
    have eq : e.node (γ,n) = e.node (γ,m) := Node.same ⟨e.node x,h,k⟩ rfl
    exact (e.atLevel γ).injective (Subtype.ext (congrArg Node.val eq))
  linear {p x y z} h k l := by
    have co : Compatible (e.node z) (e.node y) := ⟨e.node x,k,h⟩
    have heights : (e.node z).height ≤ (e.node y).height := max_le_max le_rfl l
    rcases heights.eq_or_lt with eq|lt
    · exact (Node.same co eq).ge
    · exact Or.inr (Node.pred_of_lt co lt)
  normal p x γ h := ⟨p,le_rfl,e.above x γ h⟩
  previous p x γ h := ⟨p,le_rfl,e.below x γ h⟩

end Numbered
end Continuum.Iteration
end
