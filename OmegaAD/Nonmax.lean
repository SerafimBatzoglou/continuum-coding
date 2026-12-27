import OmegaAD.Preservation

/-! Row zero is an explicit obstacle to maximality in both versions. -/
noncomputable section
namespace OmegaAD
open Continuum Forcing Value Set Pattern Logic StationaryName Cardinal
variable {P : Type} [Preorder P] [Nonempty P] {A : Forcing.Name P}
    {on : Bool} {e : Table} {p : P}

def rowZero : Bits := {x | ∃ i t, coords.mark (nat 0,i,t) = x}

def Nonmax (P : Type) [Preorder P] [Nonempty P] :=
  Unbounded (check P rowZero) = ⊤ ∧ ∀ on A p, (members (P := P) on A).atCond p →
    (Bounded A (check P rowZero)).atCond p ∧
    (⨆ x : rowZero, A x.val).atCond p ∧
    ∀ q ≤ p, ∀ x y : rowZero, (A x.val).atCond q → (A y.val).atCond q → x = y

theorem row_long (P : Type) [Preorder P] : Unbounded (check P rowZero) = ⊤ := by
  apply Value.ext
  intro p
  refine iff_of_true ((all_at ..).mpr ?_) trivial
  intro b
  have inj : Function.Injective (fun i => coords.mark (nat 0,i,true)) :=
    fun _ _ h => congrArg (fun z => z.2.1) (coords.mark.injective h)
  obtain ⟨i,l⟩ := longRange inj b
  exact (some_at ..).mpr fun q _ => ⟨q,le_rfl,⟨_,l⟩,i,true,rfl⟩

omit [Nonempty P] in
theorem unique_zero (s : e.Single) (h : Scan coords on e A p) (q : P) (k : q ≤ p)
    (x y : rowZero) (u : (A x.val).atCond q) (v : (A y.val).atCond q) : x = y := by
  obtain ⟨i,t,g⟩ := x.property
  obtain ⟨j,b,f⟩ := y.property
  rw [← g] at u
  rw [← f] at v
  obtain ⟨m,_,l⟩ := h.control q k _ _ _ u
  obtain ⟨n,_,d⟩ := h.control q k _ _ _ v
  have a := s ∅ _ i j ⟨m,fun z w => ((zero_le z).not_gt w).elim⟩
    ⟨n,fun z w => ((zero_le z).not_gt w).elim⟩
  have c := (l q le_rfl).symm.trans (d q le_rfl)
  have tb : t = b := by cases t <;> cases b <;> simp_all
  exact Subtype.ext (by rw [← g,← f,a,tb])

theorem nonmax (cp : ClosurePoints ℵ₁ P) (s : e.Single)
    (H : Comparison (valid (P := P) Tree.tests) e) : Nonmax P := by
  refine ⟨row_long P,?_⟩
  intro on A p ok
  rw [identified] at ok
  have h := H.scan cp ok
  have one := unique_zero s h
  have hit : (⨆ x : rowZero, A x.val).atCond p := by
    apply (some_at ..).mpr
    intro q k
    obtain ⟨r,l,i,t,u⟩ := h.total q k (nat 0)
    exact ⟨r,l,⟨_,i,t,rfl⟩,u⟩
  refine ⟨(some_at ..).mpr ?_,hit,one⟩
  intro q k
  obtain ⟨r,l,x,u⟩ := (some_at ..).mp hit q k
  refine ⟨r,l,inc x.val,(all_at ..).mpr ?_⟩
  intro y t g a
  have d := one t (g.trans (l.trans k)) x ⟨y.val,a.2⟩ (Value.down _ g u) a.1
  exact (inc_le.mp y.property).ne (congrArg Subtype.val d)

end OmegaAD
