import Continuum.RootSearch

/-! # Antichains of support choices with increasing indices and common traces -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {θ ρ : Cardinal.{0}} {P R V X Y : Type} [Preorder P] [Preorder R]
    {p q : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

structure Pick (s : X → Set V) (W : X → P → Prop) (root : Set V) (p : P) where
  row : (Projection.id P).Row p (fun _ => True)
  val : row.dom → X
  ok : ∀ a, W (val a) a.val
  contains : ∀ a, root ⊆ s (val a)

def Earlier (idx : X → Index ρ) (u v : Pick s W root p) :=
  ∀ (a : u.row.dom) (b : v.row.dom), Compatible a.val b.val →
    idx (u.val a) < idx (v.val b) ∧ s (u.val a) ∩ s (v.val b) ⊆ root

theorem Room.next (h : Room θ s idx W root p) (A : Arithmetic θ ρ)
    (cl : ShortClosed ρ P) (small : ∀ x, #(s x) < θ) (i : Index ρ)
    (H : Iio i → Pick s W root p) :
    ∃ z : Pick s W root p, ∀ j, Earlier idx (H j) z := by
  let Good (v : P) (x : X) :=
    W x v ∧ root ⊆ s x ∧ ∀ j (a : (H j).row.dom), Compatible a.val v →
      idx ((H j).val a) < idx x ∧ s ((H j).val a) ∩ s x ⊆ root
  let U := {v | v ≤ p ∧ ∃ x, Good v x}
  have many (q : P) (l : q ≤ p) : ∃ r ≤ q, r ∈ U := by
    obtain ⟨r,d,a,sub⟩ := Projection.align (π := Projection.id P) (D := fun _ _ => True)
      (x := p) A.high cl (i := i) (fun j => (H j).row) q l
    let f (j) := (H j).val (a j)
    obtain ⟨b,g⟩ := A.high.strict_bound (Index.small i) (idx ∘ f)
    have k := Delta.union_bound A.reg.aleph0_le (A.small (Index.small i))
      (f := fun j => s (f j)) (fun j => (small _).le)
    obtain ⟨t,e,x,w,u,m,y⟩ := h r (d.trans l) b _ k
    refine ⟨t,e.trans d,e.trans (d.trans l),x,w,m,?_⟩
    rintro j z ⟨o,k',b'⟩
    have eq : z = a j := Subtype.ext (by
      by_contra ne
      exact (H j).row.anti z.property (a j).property ne ⟨o,k',b'.trans (e.trans (sub j))⟩)
    subst z
    exact ⟨(g j).trans_le u,fun v hv => y ⟨hv.2,mem_iUnion.mpr ⟨j,hv.1⟩⟩⟩
  obtain ⟨T,sub,anti,pred⟩ := antichain U
  choose v hv using fun t : T => (sub t.property).2
  have total (q : P) (l : q ≤ p) : ∃ r ∈ T, Compatible q r := by
    obtain ⟨r,k,m⟩ := many q l
    obtain ⟨z,e,w,u,b⟩ := pred r m
    exact ⟨z,e,w,u.trans k,b⟩
  let R : (Projection.id P).Row p (fun _ => True) :=
    ⟨T,anti,total,Subtype.val,fun _ => le_rfl,fun t => (sub t.property).1,fun _ => trivial⟩
  exact ⟨⟨R,v,fun t => (hv t).1,fun t => (hv t).2.1⟩,
    fun j a b => (hv b).2.2 j a⟩

theorem Room.rows (h : Room θ s idx W root p) (A : Arithmetic θ ρ)
    (cl : ShortClosed ρ P) (small : ∀ x, #(s x) < θ) :
    ∃ F : Index ρ → Pick s W root p, ∀ i j, i < j → Earlier idx (F i) (F j) := by
  choose step ok using h.next A cl small
  let F := wellFounded_lt.fix (C := fun _ : Index ρ => Pick s W root p)
    (fun i g => step i (fun j => g j.val j.property))
  have eq (j) : F j = step j (fun a => F a.val) := WellFounded.fix_eq _ _ _
  refine ⟨F,fun i j l => ?_⟩
  rw [eq j]
  exact ok j (fun a => F a.val) ⟨i,l⟩

end Continuum.Preparation
end
