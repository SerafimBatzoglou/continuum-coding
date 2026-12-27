import SingularCoverSentence
/-! The relativization domain for local constructible queries.
Every point of the level at an uncountable initial ordinal has a small
transitive cover. The reverse inclusion does not assume regularity. -/
noncomputable section
namespace Singular.Godel
open Continuum Continuum.Language Matrix Cardinal Ordinal
variable {κ μ : Cardinal.{0}} {x b A : Z}
def stageTest : Matrix (Bool ⊕ Bool) :=
  checkM (.inl false) (.inl true) (.inr false) (.inr true)

theorem smallTrace (inf : ℵ₀ ≤ κ) (a b : Height.H (Order.succ κ))
    (o : b.val.IsOrdinal) :
    ∃ M w : Height.H (Order.succ κ), M.val = stage a.val b.val ∧
    ∃ U ∈ w.val, ∃ F ∈ w.val, Trace U a.val F b.val M.val := by
  obtain ⟨w,_,d⟩ := (certificate a.val b.val (stage a.val b.val)).mpr ⟨o,rfl⟩
  obtain ⟨v,h⟩ := (smallWitness inf stageTest (duoArgs a b)).mpr
    ⟨duoArgs (stage a.val b.val) w,(checkEval _ _ _ _ _).mpr ⟨o,d⟩⟩
  have t := ((checkEval _ _ _ _ _).mp
    ((Matrix.absolute (closedAt _) _ _).mp h)).2
  refine ⟨v false,v true,?_,t⟩
  exact ((certificate _ _ _).mp ⟨(v true).val,o,t⟩).2

theorem smallStage (inf : ℵ₀ ≤ κ) (ha : Height.At (Order.succ κ) A)
    (hb : Height.At (Order.succ κ) b) (o : b.IsOrdinal) :
    Height.At (Order.succ κ) (stage A b) := by
  obtain ⟨M,_,e,_⟩ := smallTrace inf ⟨A,ha⟩ ⟨b,hb⟩ o
  exact e ▸ M.property

theorem smallOrd (inf : ℵ₀ ≤ κ) (o : b.IsOrdinal) (h : b.card ≤ κ) :
    Height.At (Order.succ κ) b :=
  Height.cover inf _ (Height.inside o.isTransitive h b (fun _ m => m))

theorem smallEmpty (inf : ℵ₀ ≤ κ) : Height.At (Order.succ κ) ∅ :=
  smallOrd inf ZFSet.isOrdinal_empty (by simp)

theorem localBound (h : ℵ₀ < μ) (d : Height.At μ x) :
    ∃ κ, ℵ₀ ≤ κ ∧ κ < μ ∧ Height.At (Order.succ κ) x := by
  obtain ⟨z,t,l,m⟩ := d
  exact ⟨max ℵ₀ z.card,le_max_left _ _,max_lt h l,z,t,
    Order.lt_succ_iff.mpr (le_max_right _ _),m⟩

def site (μ : Cardinal.{0}) := stage ∅ μ.ord.toZFSet

theorem ordMem (o : b.IsOrdinal) : b ∈ μ.ord.toZFSet ↔ b.card < μ := by
  have e : b.rank.card = b.card := by rw [← card_toZFSet,o.toZFSet_rank_eq]
  conv_lhs => rhs; rw [← o.toZFSet_rank_eq]
  rw [toZFSet_mem_toZFSet_iff,lt_ord,e]

theorem site_eq (h : ℵ₀ < μ) :
    x ∈ site μ ↔ ClassOf ∅ x ∧ Height.At μ x := by
  constructor
  · intro m
    refine ⟨⟨_,ZFSet.isOrdinal_toZFSet _,m⟩,?_⟩
    obtain ⟨i,k,d⟩ := stage_mem.mp m
    have o := (ZFSet.isOrdinal_toZFSet _).mem k
    let κ := max ℵ₀ i.card
    have lt : κ < μ := max_lt h ((ordMem o).mp k)
    have inf : ℵ₀ ≤ κ := le_max_left _ _
    have cap : (insert i i).card ≤ κ :=
      ZFSet.card_insert_le.trans ((add_le_add_left (le_max_right _ _) 1).trans_eq
        (Cardinal.add_one_eq inf))
    have a := smallStage inf (smallEmpty inf) (smallOrd inf (ZFSet.isOrdinal_succ o) cap)
      (ZFSet.isOrdinal_succ o)
    exact Height.mono (Order.succ_le_iff.mpr lt) (Height.down a
      (extendStage (ZFSet.mem_insert_iff.mpr (.inl rfl)) d))
  · rintro ⟨c,m⟩
    obtain ⟨κ,inf,lt,d⟩ := localBound h m
    obtain ⟨w,q⟩ := (condensation inf ⟨∅,smallEmpty inf⟩ ⟨x,d⟩).mpr c
    obtain ⟨i,k,M,_,_,_,⟨o,_,_,_,_,t⟩,v⟩ := (coversEval _ _ _ _).mp
      ((Matrix.absolute (closedAt _) _ _).mp q)
    have l : i.card ≤ κ := ((Height.at_succ inf _).mp (Height.down w.property k)).self
    exact increase ((ordMem o).mpr (l.trans_lt lt)) (stageUnique t o ▸ v)

theorem siteSmall (inf : ℵ₀ ≤ μ) : Height.At (Order.succ μ) (site μ) :=
  smallStage inf (smallEmpty inf)
    (smallOrd inf (ZFSet.isOrdinal_toZFSet _) ((card_toZFSet _).trans (card_ord _)).le)
    (ZFSet.isOrdinal_toZFSet _)

end Singular.Godel
end
