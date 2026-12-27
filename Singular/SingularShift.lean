import SingularCones
/-! Coding upward cones of a single tree again as trees of the same height. -/
noncomputable section
namespace SingularProduct.Shift
open Cardinal Ordinal Continuum LevelTree Set
variable {ρ : Cardinal.{0}} {L : LevelTree ρ}

theorem iso (reg : RegularHeight ρ) (a : Index ρ) :
    Nonempty (Index ρ ≃o ↥(Ici a)) := by
  have upper : typeLT ↥(Ici a) ≤ typeLT (Index ρ) :=
    type_le_iff'.mpr ⟨⟨Function.Embedding.subtype _,Iff.rfl⟩⟩
  have co : IsCofinal (Ici a) :=
    fun i => ⟨max i a,le_max_right i a,le_max_left i a⟩
  have low : typeLT (Index ρ) ≤ typeLT ↥(Ici a) := by
    rw [type_toType,ord_le,card_type]
    exact reg.cof_eq.ge.trans (Order.cof_le co)
  obtain ⟨e⟩ := type_eq.mp (le_antisymm low upper)
  refine ⟨⟨e.toEquiv,?_⟩⟩
  intro i j
  exact le_iff_le_iff_lt_iff_lt.mpr (e.map_rel_iff (a := j) (b := i))

structure Cut (root : L.Node) where
  shift : Index ρ ≃o ↥(Ici root.height)
namespace Cut
variable {root : L.Node} (c : Cut root)

def high (a : Index ρ) := (c.shift a).val
theorem highLt {a b : Index ρ} : c.high a < c.high b ↔ a < b :=
  c.shift.lt_iff_lt
theorem highLe {a b : Index ρ} : c.high a ≤ c.high b ↔ a ≤ b :=
  c.shift.le_iff_le
theorem highIn (a : Index ρ) : root.height ≤ c.high a := (c.shift a).property
theorem back {a : Index ρ} (h : root.height ≤ a) : ∃ i, c.high i = a :=
  ⟨c.shift.symm ⟨a,h⟩,congrArg Subtype.val (c.shift.apply_symm_apply ⟨a,h⟩)⟩

def mark (root : L.Node) (v : Index ρ) := v = root.val ∨ L.pred root.val v
theorem advance {u v : Index ρ} (h : mark root u) (p : L.pred u v) : mark root v := by
  rcases h with rfl|q
  · exact Or.inr p
  · exact Or.inr (L.trans q p)
theorem reach {a v : Index ρ} (m : v ∈ L.level a) (h : mark root v) :
    root.height ≤ a := by
  rcases h with rfl|p
  · exact (L.disjoint root.mem m).le
  · exact (L.increasing root.mem m p).le

def cone (c : Cut root) (norm : L.Normal) : LevelTree ρ where
  level a := {v | v ∈ L.level (c.high a) ∧ mark root v}
  pred u v := mark root u ∧ L.pred u v
  onto a := by
    obtain ⟨w,l,h⟩ : ∃ w : L.Node, w ≤ root ∧ w.height = c.high a := by
      rcases (c.highIn a).eq_or_lt with e|t
      · exact ⟨root,le_rfl,e⟩
      · exact norm root _ t
    exact ⟨w.val,h ▸ w.mem,l.imp_left (congrArg Node.val)⟩
  disjoint {i j v} a b := le_antisymm
    (c.highLe.mp (L.disjoint a.1 b.1).le) (c.highLe.mp (L.disjoint b.1 a.1).le)
  typed {u v} h := by
    obtain ⟨i,j,a,b,l⟩ := L.typed h.2
    obtain ⟨k,rfl⟩ := c.back (reach a h.1)
    obtain ⟨m,rfl⟩ := c.back ((c.highIn k).trans l.le)
    exact ⟨k,m,⟨a,h.1⟩,⟨b,advance h.1 h.2⟩,c.highLt.mp l⟩
  trans p q := ⟨p.1,L.trans p.2 q.2⟩
  previous {i j v} l h := by
    have ij := c.highLt.mpr l
    obtain ⟨u,⟨hu,uv⟩,one⟩ := L.previous ij h.1
    have mk : mark root u := by
      have rv : L.pred root.val v := h.2.resolve_left fun e =>
        ij.ne (le_antisymm ij.le ((L.disjoint h.1 (e.symm ▸ root.mem)).le.trans (c.highIn i)))
      rcases (c.highIn i).eq_or_lt with eq|lt
      · exact Or.inl (L.pred_unique hu (eq ▸ root.mem) uv rv)
      · exact Or.inr (L.compare root.mem hu rv uv lt)
    exact ⟨u,⟨⟨hu,mk⟩,mk,uv⟩,fun _ b => one _ ⟨b.1.1,b.2.2⟩⟩
  linear p q := by
    rcases L.linear p.2 q.2 with h|h|h
    · exact Or.inl ⟨p.1,h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨q.1,h⟩)
end Cut
end SingularProduct.Shift
