import SingularWideRow
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks LevelTree
open SingularProduct (Twin)
open SingularProduct.Moving (Tag)
open Singular.Rows (Basic synBasic Extends IsNode Common Every SomeNode Shape Complete
  synShape synComplete synTr Deck Along Meet Extra ExtraMeet synDeck synMeet
  synAlong synExtra synExtraMeet side sides valuesOf atIdx)
variable {κ : Cardinal.{0}}
variable {n : Row κ} {L P i : Z} {T : LevelTree (ht n)}

structure Models (L P i : Z) (T : LevelTree (ht n)) : Prop where
  level : ∀ k x : N n, tr i (pt k) (pt x) ∈ L ↔ x ∈ T.level k
  pred : ∀ x y : N n, tr i (pt x) (pt y) ∈ P ↔ T.pred x y

theorem basic_iff : Basic (heightSet n) L P i ↔ ∃ T : LevelTree (ht n), Models L P i T := by
  simp only [Basic,allPt,exPt,pt_inj.eq_iff,pt_lt]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    let A (k : N n) := {x : N n | tr i (pt k) (pt x) ∈ L}
    let B (x y : N n) := tr i (pt x) (pt y) ∈ P
    let X : LevelTree (ht n) := ⟨A,B,a,fun {_ _ _} => b _ _ _,
      fun {_ _} => c _ _,fun {_ _ _} => d _ _ _,fun {_ _ _} => e _ _ _,
      fun {_ _ _} => f _ _ _⟩
    exact ⟨X,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  · rintro ⟨X,m⟩
    simp only [m.level,m.pred]
    exact ⟨X.onto,fun _ _ _ => X.disjoint,fun _ _ => X.typed,fun _ _ _ => X.trans,
      fun _ _ _ => X.previous,fun _ _ _ => X.linear⟩

def nodeId (x : T.Node) := pt x.val

theorem nodeInj : Function.Injective (nodeId (T := T)) := fun _ _ e => Node.ext (pt_inj e)

theorem Models.le (m : Models L P i T) (x y : T.Node) :
    Extends P i (nodeId x) (nodeId y) ↔ x ≤ y := by
  unfold Extends
  rw [nodeInj.eq_iff,nodeId,nodeId,m.pred]
  rfl

theorem Models.common (m : Models L P i T) (x y : T.Node) :
    Common P i (nodeId x) (nodeId y) ↔ Compatible x y := by
  rw [Common,m.le,m.le]
  exact ⟨fun h => h.elim (fun b => ⟨x,le_rfl,b⟩) (fun b => ⟨y,b,le_rfl⟩),
    Node.comparable⟩

theorem Models.node (m : Models L P i T) (x : Z) :
    (x ∈ heightSet n ∧ IsNode (heightSet n) L i x) ↔ ∃ a : T.Node, nodeId a = x := by
  rw [IsNode,exPt]
  constructor
  · rintro ⟨h,k,b⟩
    obtain ⟨u,rfl⟩ := pt_onto (μ := ht n) h
    exact ⟨⟨u,k,(m.level _ _).mp b⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨memHeight _,a.height,(m.level _ _).mpr a.mem⟩

theorem Models.every (m : Models L P i T) (f : Z → Z → Prop) :
    Every (heightSet n) L i f ↔ ∀ x : T.Node, f (nodeId x) (pt x.height) := by
  simp only [Every,allPt,m.level]
  exact ⟨fun h x => h _ _ x.mem,fun h x k b => h ⟨x,k,b⟩⟩
theorem Models.some (m : Models L P i T) (f : Z → Z → Prop) :
    SomeNode (heightSet n) L i f ↔ ∃ x : T.Node, f (nodeId x) (pt x.height) := by
  simp only [SomeNode,exPt,m.level]
  exact ⟨fun ⟨x,k,b,a⟩ => ⟨⟨x,k,b⟩,a⟩,fun ⟨x,a⟩ => ⟨_,_,x.mem,a⟩⟩

theorem Models.shape (m : Models L P i T) :
    Shape (heightSet n) L P i ↔ T.Normal ∧ T.Splitting := by
  simp only [Shape,m.every,m.some,allPt,m.le,nodeInj.eq_iff,pt_inj.eq_iff,pt_lt,Normal,Splitting,
    le_iff_eq_or_lt]


variable {M R : Z}
theorem narrow (l : Local κ M) (m : R ∈ M) :
    (¬FitsIn M (widthSet n) R) ↔ R.card < width n := by
  rw [l.fits (incl l (widthSmall n)) m,widthSet,card_toZFSet,card_ord,not_le]

theorem Models.complete (h : Models L P i T) (l : Local κ M) :
    Complete M (widthSet n) (heightSet n) L P i ↔ NodeClosed (width n) T := by
  constructor
  · intro s J f sz dir
    let g (j : J) := nodeId (f j)
    let A := ZFSet.range g
    have sm := ZFSet.lift_card_range_le (f := g)
    simp only [Cardinal.lift_id] at sm
    have m : A ∈ M :=
      incl l (gather g (sz.le.trans (widthBound _)) fun j => ptSmall _)
    have nodes (x : Z) (k : x ∈ A) : x ∈ heightSet n ∧ IsNode (heightSet n) L i x := by
      obtain ⟨j,rfl⟩ := valuesOf g x k
      exact (h.node _).mpr ⟨f j,rfl⟩
    have common (x : Z) (k : x ∈ A) (y : Z) (d : y ∈ A) :
        ∃ z ∈ A, Extends P i z x ∧ Extends P i z y := by
      obtain ⟨u,rfl⟩ := valuesOf g x k
      obtain ⟨v,rfl⟩ := valuesOf g y d
      obtain ⟨w,a,b⟩ := dir u v
      exact ⟨_,ZFSet.mem_range_self w,(h.le _ _).mpr a,(h.le _ _).mpr b⟩
    obtain ⟨z,t⟩ := (h.some _).mp (s A m ((narrow l m).mpr (sm.trans_lt sz)) nodes common)
    exact ⟨z,fun j => (h.le _ _).mp (t _ (ZFSet.mem_range_self j))⟩
  · intro cl A m small nodes dir
    have a (j : Height.Idx A) := (h.node _).mp (nodes _ (Height.enum A j).property)
    choose f eq using a
    have directed : Directed (· ≥ ·) f := by
      intro u v
      obtain ⟨x,b,c,d⟩ := dir _ (Height.enum A u).property _ (Height.enum A v).property
      obtain ⟨w,rfl⟩ := atIdx x b
      rw [← eq w,← eq u] at c
      rw [← eq w,← eq v] at d
      exact ⟨w,(h.le _ _).mp c,(h.le _ _).mp d⟩
    obtain ⟨z,b⟩ := cl f ((narrow l m).mp small) directed
    apply (h.some _).mpr
    refine ⟨z,?_⟩
    intro x k
    obtain ⟨j,rfl⟩ := atIdx x k
    rw [← eq j]
    exact (h.le _ _).mpr (b j)


end Singular.Wide
end
