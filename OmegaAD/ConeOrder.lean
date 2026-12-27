import OmegaAD.Specialize

noncomputable section
namespace OmegaAD.Tree.Roots
open Continuum Value Forcing Pattern
variable {T : I → Ground} (D : Roots T)
    {a b c : I} {x y z : D.Tuple}

theorem lt (h : D.edge a x b y) : a < b :=
  ((T _).typed (h (Classical.arbitrary D.X))).1

theorem trans (h : D.edge a x b y) (k : D.edge b y c z) :
    D.edge a x c z := fun i => (T _).trans (h i) (k i)

theorem precedes (h : D.edge a x c z) (k : D.edge b y c z) (l : a < b) :
    D.edge a x b y := fun i => (T _).linear (h i) (k i) l

theorem unique (h : D.edge a x b z) (k : D.edge a y b z) :
    x = y := funext fun i => (T _).unique (h i) (k i)

theorem nodes_of_edge (u : D.nodes a x) (h : D.edge a x b y) :
    D.nodes b y := fun i => (T _).trans (u i) (h i)

theorem above_node (u : D.nodes a x) (l : a < b) :
    ∃ y, D.nodes b y ∧ D.edge a x b y := by
  choose f hf using fun i => (T _).extend l ((T _).typed (u i)).2.2
  exact ⟨f,D.nodes_of_edge u hf,hf⟩

theorem lower_node (u : D.nodes b y) (h : D.height < a) (l : a < b) :
    ∃ x, D.nodes a x ∧ D.edge a x b y := by
  choose f hf using fun i => (T (D.tree i)).project l ((T _).typed (u i)).2.2
  exact ⟨f,fun i => (T _).linear (u i) (hf i) h,hf⟩

theorem side (u : D.nodes a x) (v : D.nodes b y) (l : inc a < b) :
    ∃ z, D.nodes (inc a) z ∧ D.edge a x (inc a) z ∧ ¬D.edge (inc a) z b y := by
  obtain ⟨w,_,hw⟩ := D.lower_node v ((D.above u).trans (inc_higher _)) l
  choose f m hf using fun i => (T (D.tree i)).split ((T _).typed (u i)).2.2 (w i)
  refine ⟨f,D.nodes_of_edge u hf,hf,fun h => ?_⟩
  exact (m (Classical.arbitrary D.X)).ne (congrFun (D.unique hw h) _)

structure Cond where
  level : I
  tuple : D.Tuple
  belongs : D.nodes level tuple

instance : Nonempty D.Cond := by
  obtain ⟨x,h⟩ := D.extend (inc_higher _)
  exact ⟨⟨_,x,h⟩⟩

instance : PartialOrder D.Cond where
  le u v := u = v ∨ D.edge v.level v.tuple u.level u.tuple
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro u v w (rfl|h) (rfl|k)
    · exact .inl rfl
    · exact .inr k
    · exact .inr h
    · exact .inr (D.trans k h)
  le_antisymm := by
    rintro u v (h|h) k
    · exact h
    · exact k.elim Eq.symm (fun d => ((D.lt h).asymm (D.lt d)).elim)

theorem monotone {u v : D.Cond} (l : u ≤ v) : v.level ≤ u.level := by
  rcases l with rfl|h
  · exact le_rfl
  · exact (D.lt h).le

theorem edge_of_compatible {u v : D.Cond} (co : Compatible u v)
    (l : u.level < v.level) : D.edge u.level u.tuple v.level v.tuple := by
  obtain ⟨z,m,n⟩ := co
  rcases n with rfl|e
  · exact m.resolve_left fun h => l.ne (congrArg Cond.level h.symm)
  rcases m with rfl|d
  · exact (l.asymm (D.lt e)).elim
  · exact D.precedes d e l

end OmegaAD.Tree.Roots
