module

public import Continuum.Decoder

/-! # The two prescriptions, the actual key, and correctness from table unions -/

@[expose] public section
namespace Continuum.Decoder
open Cardinal Packing Table Table.Cond

/-- The key has no extra entries off the range of the tuple map. -/
def keyOf (P : First) : Set Mu :=
  {i | ∃ u v s, P u v = some s ∧ base (u,v,s) = i}

theorem encodes_key (P : First) : Encodes (keyOf P) P := by
  intro u v s
  constructor
  · exact fun h => ⟨u,v,s,h,rfl⟩
  · rintro ⟨u',v',s',h,e⟩
    have eq := base.injective e
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact h

/-- Assign false to all unrequested slots. -/
noncomputable def upperData (U : Forest) : Address (ℵ_ 2) → Bool :=
  Function.extend predicate (fun ⟨j,k,u,v⟩ => (U j).bit k u v) (fun _ => false)

noncomputable def firstData (Q : Second) : Address ℵ₁ → Bool :=
  Function.extend cell (fun ⟨u,v,s⟩ => decide (Q u v = some s)) (fun _ => false)

theorem upperData_eq (U : Forest) (j : Lambda) (k : Fin 3) (u v : Kappa) :
    upperData U (predicate (j,k,u,v)) = (U j).bit k u v :=
  predicate.injective.extend_apply _ _ _

theorem firstData_eq (Q : Second) (u v : Kappa) (s : Bool) :
    firstData Q (cell (u,v,s)) = decide (Q u v = some s) :=
  cell.injective.extend_apply _ _ _

variable {I J : Type}

theorem upper_union {U : Forest} (q : I → Cond (upperData U))
    (dir : Directed (· ≥ ·) q) (meets : Meets q) (j : Lambda) :
    ReadsTree (unionTable q) j (U j) := by
  intro k u v
  rw [← upperData_eq]
  exact reads q dir meets _

theorem first_union {Q : Second} (p : J → Cond (firstData Q))
    (dir : Directed (· ≥ ·) p) (meets : Meets p) :
    ReadsTable (unionTable p) Q := by
  intro u v s
  rw [← firstData_eq]
  exact reads p dir meets _

/-- No uniqueness, decoding, or table reading hypotheses are needed here.
The directed families and branch hypotheses are required in a common universe. -/
noncomputable def ofUnions {U : Forest} {T : Family} {r : Lambda → RealCode}
    (q : I → Cond (upperData U)) (dq : Directed (· ≥ ·) q) (mq : Meets q)
    (p : J → Cond (firstData (unionTable q))) (dp : Directed (· ≥ ·) p) (mp : Meets p)
    (chosen : ∀ j, (U j).HasBranch ↔ j ∈ selected T)
    (sides : ∀ b n s, (T b n s).HasBranch ↔ s = digit (r b) n) :
    Setup (keyOf (unionTable p)) r where
  P := unionTable p
  Q := unionTable q
  U := U
  T := T
  key := encodes_key _
  tables := first_union p dp mp
  upper := upper_union q dq mq
  chosen := chosen
  sides := sides

end Continuum.Decoder
