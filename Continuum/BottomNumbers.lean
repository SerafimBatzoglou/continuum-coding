module

public import Continuum.IterationBranches

/-! # Infinite levels of the independent splitting trees at ω₁ -/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Cardinal LevelTree Set

variable {J : Type} {L : J → LevelTree ℵ₁} {T : LevelTree ℵ₁}

theorem level_small (indep : Independent ℵ₀ L) (j : J) (γ : Mu) :
    #((L j).level γ) ≤ ℵ₀ := by
  by_contra! big
  have cc := indep {j} (lt_aleph0_iff_set_finite.mpr (finite_singleton _))
  have many : ℵ₁ ≤ #((L j).level γ) := succ_aleph0.ge.trans (Order.succ_le_iff.mpr big)
  let f (x : ↥((L j).level γ)) : (L j).Node := ⟨x.val,γ,x.property⟩
  obtain ⟨a,b,ne,z,l,r⟩ := cc.many (fun x => LevelTree.Product.single (f x)) many
  let t : ↥({j} : Set J) := ⟨j,rfl⟩
  have h : Compatible (f a) (f b) := ⟨z t,l t,r t⟩
  exact ne (Subtype.ext (congrArg Node.val (Node.same h rfl)))

/-- Split off the path to a fixed node immediately above each earlier
height, and extend the alternative back up to the prescribed level. -/
theorem level_large (norm : T.Normal) (split : T.Splitting) (γ : Mu) :
    #(Iio γ) ≤ #(T.level γ) := by
  obtain ⟨a,ha⟩ := T.onto γ
  let x : T.Node := ⟨a,γ,ha⟩
  have step (i : Iio γ) : ∃ y : T.Node, y.height = γ ∧
      ∃ z : T.Node, z.height = i.val ∧ x ≤ z ∧ y ≤ z ∧
        ∀ w : T.Node, x ≤ w → i.val < w.height → ¬ y ≤ w := by
    obtain ⟨z,hz,xz⟩ := x.project (i := i.val) i.property.le
    obtain ⟨u,v,l,r,ne,lt,eq,next⟩ := split z
    have le := next γ (hz.trans_lt i.property)
    obtain ⟨t,ht,xt⟩ := x.project (i := u.height) le
    have alt : ∃ b : T.Node, b ≤ z ∧ b.height = u.height ∧ b ≠ t := by
      by_cases h : u = t
      · exact ⟨v,r,eq.symm,h ▸ ne.symm⟩
      · exact ⟨u,l,rfl,h⟩
    obtain ⟨b,bz,hb,bt⟩ := alt
    obtain ⟨y,yb,hy⟩ := norm.dense b γ
    obtain ⟨d,hd,yd⟩ := y.project hy
    have db : d ≤ b := by
      have co : Compatible b d := ⟨y,yb,yd⟩
      rcases (hb.le.trans (le.trans_eq hd.symm)).eq_or_lt with h|h
      · exact (Node.same co h).ge
      · exact Or.inr (Node.pred_of_lt co h)
    refine ⟨d,hd,z,hz,xz,db.trans bz,?_⟩
    intro w xw iw dw
    have tw : Compatible t w := ⟨x,xt,xw⟩
    have wt : w ≤ t := by
      rcases (ht.le.trans (next _ (hz.trans_lt iw))).eq_or_lt with h|h
      · exact (Node.same tw h).ge
      · exact Or.inr (Node.pred_of_lt tw h)
    exact bt (Node.same ⟨d,db,dw.trans wt⟩ (hb.trans ht.symm))
  choose y hy z hz xz yz omitNode using step
  let f (i : Iio γ) : ↥(T.level γ) := ⟨(y i).val,hy i ▸ (y i).mem⟩
  have diff (i k : Iio γ) (lt : i < k) (eq : f i = f k) : False := by
    have e : y i = y k := Node.ext (congrArg Subtype.val eq)
    exact omitNode i (z k) (xz k) (lt_of_lt_of_eq lt (hz k).symm) (e.le.trans (yz k))
  apply mk_le_of_injective (f := f)
  intro i k eq
  rcases lt_trichotomy i k with h|h|h
  · exact (diff i k h eq).elim
  · exact h
  · exact (diff k i h eq.symm).elim

def numbered (indep : Independent ℵ₀ L) (norm : ∀ j, (L j).Normal)
    (split : ∀ j, (L j).Splitting) (j : J) : Numbered (L j) := by
  apply Numbered.of_count (norm j)
  intro γ h
  apply le_antisymm (level_small indep j γ)
  refine le_trans ?_ (level_large (norm j) (split j) γ)
  have eq : #(Iio firstLevel) = ℵ₀ := by
    rw [← Index.rank_card,firstLevel,Index.rank_ofOrd,Ordinal.card_omega0]
  exact eq.ge.trans (mk_le_mk_of_subset (Iio_subset_Iio h))

end Continuum.Iteration
end
