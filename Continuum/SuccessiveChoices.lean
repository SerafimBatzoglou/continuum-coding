import Continuum.ClosedProjection
import Continuum.QuotientChain

/-! # Choosing successive labels in the earlier forcing -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest
variable {θ ρ κ : Cardinal.{0}} {P R I X : Type} [Preorder P] [Preorder R]
    {π : Projection R P} {p : P} {W : X → P → Prop} {rel : X → X → Prop}

structure DecisionRow (p : P) (W : X → P → Prop) where
  row : (Projection.id P).Row p (fun _ => True)
  val : row.dom → X
  ok : ∀ a, W (val a) a.val
  le : ∀ a : row.dom, a.val ≤ p

def Extensible (θ : Cardinal.{0}) (p : P) (W : X → P → Prop) (rel : X → X → Prop) :=
  ∀ q ≤ p, ∀ s : Set X, #s < θ → ∃ r ≤ q, ∃ x, W x r ∧ ∀ y ∈ s, rel y x

def InOrder (rel : X → X → Prop) (a b : DecisionRow p W) :=
  ∀ i j, Compatible i.val j.val → rel (a.val i) (b.val j)

theorem Extensible.next (h : Extensible θ p W rel) (reg : RegularHeight θ)
    (cl : ShortClosed θ P) (i : Index θ) (H : Iio i → DecisionRow p W) :
    ∃ z : DecisionRow p W, ∀ j, InOrder rel (H j) z := by
  let Good (v : P) (x : X) := W x v ∧
    ∀ j (a : (H j).row.dom), Compatible a.val v → rel ((H j).val a) x
  let U := {v | v ≤ p ∧ ∃ x, Good v x}
  have many (q : P) (l : q ≤ p) : ∃ r ≤ q, r ∈ U := by
    obtain ⟨r,d,a,sub⟩ := Projection.align (π := Projection.id P) (D := fun _ _ => True)
      (x := p) reg cl (i := i) (fun j => (H j).row) q l
    let f (j) := (H j).val (a j)
    obtain ⟨t,e,x,w,u⟩ := h r (d.trans l) (range f) (mk_range_le.trans_lt (Index.small i))
    refine ⟨t,e.trans d,e.trans (d.trans l),x,w,?_⟩
    rintro j z ⟨o,k,b⟩
    have eq : z = a j := Subtype.ext (by
      by_contra ne
      exact (H j).row.anti z.property (a j).property ne ⟨o,k,b.trans (e.trans (sub j))⟩)
    subst z
    exact u _ (mem_range_self j)
  obtain ⟨T,sub,anti,pred⟩ := antichain U
  choose v hv using fun t : T => (sub t.property).2
  have total (q : P) (l : q ≤ p) : ∃ r ∈ T, Compatible q r := by
    obtain ⟨r,k,m⟩ := many q l
    obtain ⟨z,e,w,u,b⟩ := pred r m
    exact ⟨z,e,w,u.trans k,b⟩
  let R : (Projection.id P).Row p (fun _ => True) :=
    ⟨T,anti,total,Subtype.val,fun _ => le_rfl,fun t => (sub t.property).1,fun _ => trivial⟩
  exact ⟨⟨R,v,fun t => (hv t).1,fun t => (sub t.property).1⟩,fun j a b => (hv b).2 j a⟩

theorem Extensible.series (h : Extensible θ p W rel) (reg : RegularHeight θ)
    (cl : ShortClosed θ P) :
    ∃ F : Index θ → DecisionRow p W, ∀ i j, i < j → InOrder rel (F i) (F j) := by
  choose step ok using h.next reg cl
  let F := wellFounded_lt.fix (C := fun _ : Index θ => DecisionRow p W)
    (fun i g => step i (fun j => g j.val j.property))
  have eq (j) : F j = step j (fun a => F a.val) := WellFounded.fix_eq _ _ _
  refine ⟨F,fun i j l => ?_⟩
  rw [eq j]
  exact ok j (fun a => F a.val) ⟨i,l⟩

end Continuum.Preparation
end
