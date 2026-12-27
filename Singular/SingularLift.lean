import SingularShift
noncomputable section
namespace SingularProduct.Shift.Cut
open Cardinal Ordinal Continuum LevelTree Set
variable {ρ θ : Cardinal.{0}} {L : LevelTree ρ} {root : L.Node} {c : Cut root} {norm : L.Normal}

def embed (x : (c.cone norm).Node) : L.Node := ⟨x.val,c.high x.height,x.mem.1⟩
theorem below (x : (c.cone norm).Node) : embed x ≤ root :=
  x.mem.2.imp_left Node.ext
theorem le {x y : (c.cone norm).Node} : embed x ≤ embed y ↔ x ≤ y := by
  constructor
  · rintro (e|p)
    · exact Or.inl (Node.ext (congrArg (fun t : L.Node => t.val) e))
    · exact Or.inr ⟨y.mem.2,p⟩
  · rintro (e|p)
    · exact Or.inl (congrArg embed e)
    · exact Or.inr p.2

theorem onto (c : Cut root) (norm : L.Normal) (x : L.Node) (h : x ≤ root) :
    ∃ y : (c.cone norm).Node, embed y = x := by
  obtain ⟨i,hx⟩ := c.back (Node.height_le h)
  exact ⟨⟨x.val,i,⟨hx.symm ▸ x.mem,h.imp_left (congrArg Node.val)⟩⟩,Node.ext rfl⟩

theorem pair {x y : (c.cone norm).Node} :
    Compatible (embed x) (embed y) ↔ Compatible x y := by
  constructor
  · rintro ⟨z,a,b⟩
    obtain ⟨w,rfl⟩ := onto c norm z (a.trans (below x))
    exact ⟨w,le.mp a,le.mp b⟩
  · rintro ⟨z,a,b⟩
    exact ⟨embed z,le.mpr a,le.mpr b⟩

theorem complete (c : Cut root) (norm : L.Normal) (h : NodeClosed θ L) :
    NodeClosed θ (c.cone norm) := by
  intro J f sz d
  by_cases ex : Nonempty J
  · obtain ⟨j⟩ := ex
    have dir : Directed (· ≥ ·) (embed ∘ f) := by
      intro i k
      obtain ⟨m,a,b⟩ := d i k
      exact ⟨m,le.mpr a,le.mpr b⟩
    obtain ⟨z,hz⟩ := h _ sz dir
    obtain ⟨y,rfl⟩ := onto c norm z ((hz j).trans (below (f j)))
    exact ⟨y,fun i => le.mp (hz i)⟩
  · obtain ⟨y,_⟩ := onto c norm root le_rfl
    exact ⟨y,fun j => (ex ⟨j⟩).elim⟩

theorem split (c : Cut root) (norm : L.Normal) (h : L.Splitting) :
    (c.cone norm).Splitting := by
  intro x
  obtain ⟨y,z,a,b,ne,lt,eq,next⟩ := h (embed x)
  obtain ⟨u,rfl⟩ := onto c norm y (a.trans (below x))
  obtain ⟨v,rfl⟩ := onto c norm z (b.trans (below x))
  refine ⟨u,v,le.mp a,le.mp b,fun e => ne (congrArg embed e),c.highLt.mp lt,
    le_antisymm (c.highLe.mp eq.le) (c.highLe.mp eq.ge),?_⟩
  intro k l
  exact c.highLe.mp (next _ (c.highLt.mpr l))

theorem normal (c : Cut root) (norm : L.Normal) : (c.cone norm).Normal := by
  intro x i lt
  obtain ⟨y,a,eq⟩ := norm (embed x) (c.high i) (c.highLt.mpr lt)
  obtain ⟨u,rfl⟩ := onto c norm y (a.trans (below x))
  exact ⟨u,le.mp a,le_antisymm (c.highLe.mp eq.le) (c.highLe.mp eq.ge)⟩

end SingularProduct.Shift.Cut
