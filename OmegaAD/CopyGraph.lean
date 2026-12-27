import OmegaAD.Topology

/-! A set of ordered pairs in the Boolean universe, with its exact
domain and values on arbitrary set names. -/
noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Space
open Continuum Value Logic Forcing SmallName SmallName.Internal Model bSet
variable {P : Type} [Preorder P] [Nonempty P] {p : P} {e : Table} {C : Bits}

def entry (e : Table) (C : Bits) (z : Forcing.Name P) :=
  bSet.pair (write z) (write (copy e C z))

def graph (P : Type) [Preorder P] [Nonempty P] (e : Table) (C : Bits) : Obj P :=
  SmallName.family (entry (P := P) e C)

def image (P : Type) [Preorder P] [Nonempty P] (e : Table) (C : Bits) : Obj P :=
  SmallName.family (fun z => write (copy e C z))

theorem edge (X Y : Obj P) :
    (bSet.pair X Y ∈ᴮ graph P e C) =
    (X ∈ᴮ powers P) ⊓ (Y =ᴮ write (copy e C (trace X))) := by
  apply Value.ext
  intro p
  rw [power_mem]
  constructor
  · intro m
    apply Value.regular
    intro q k
    obtain ⟨r,l,z,t⟩ := (family_mem ..).mp m q k
    obtain ⟨a,b⟩ := pair_eq t
    have u : (X ⊆ᴮ K P).atCond r := by
      rw [← power_mem]
      have i : (write z ∈ᴮ powers P).atCond r := by
        rw [power_mem]
        exact Projection.BV.contained _ _
      exact mem_subst (eq_flip a) (eq_refl _ _) i
    have y := eq_write.mp (eq_trans (eq_flip a) (unpack u))
    have d := eq_write.mpr ((on_wire e C).locality _ _ r y)
    exact ⟨r,l,u,eq_trans b d⟩
  · rintro ⟨m,h⟩
    exact mem_subst (pair_of_eq (eq_flip (unpack m)) (eq_flip h)) (eq_refl _ _)
      (family_entry (entry e C) (trace X) p)

variable (h : ClosedCopy e C P)
include h

theorem subfamily (X : Obj P) : (X ∈ᴮ image P e C) ≤ (X ∈ᴮ familySet P false) := by
  intro p m
  apply Value.regular
  intro q k
  obtain ⟨r,l,z,t⟩ := (family_mem ..).mp m q k
  have u : (write (copy e C z) ∈ᴮ familySet P false).atCond r := by
    rw [written,h.into]
    trivial
  exact ⟨r,l,mem_subst (eq_flip t) (eq_refl _ _) u⟩

theorem image_iff (X : Obj P) :
    (X ∈ᴮ image P e C) = (X =ᴮ write (copy e C (back (trace X)))) := by
  apply Value.ext
  intro p
  constructor
  · intro m
    apply Value.regular
    intro q k
    obtain ⟨r,l,z,t⟩ := (family_mem ..).mp m q k
    have u := Projection.BV.get_subst 1 t
    change (write (back (trace X)) =ᴮ write (back (trace (write (copy e C z))))).atCond r at u
    have a : trace (write (copy e C z)) = copy e C z := Coordinates.trace_write _ _
    rw [a,h.recovers] at u
    exact ⟨r,l,eq_trans t (eq_flip (eq_write.mpr (h.forward.locality _ _ _ (eq_write.mp u))))⟩
  · intro t
    exact mem_subst (eq_flip t) (eq_refl _ _)
      (family_entry (fun z => write (copy e C z)) (back (trace X)) p)

end OmegaAD.Space
