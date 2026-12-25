module

public import Continuum.TowerTrees

/-! # Every coordinate of the proposed subset and its extra stationarity position -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal

variable {m i : ℕ}

namespace Syntax
open Tuple
variable {Γ : Type 1} {C : Context m Γ}

variable {n : ℕ} {Γ : Type 1} {C : Context (n+1) Γ}

def oneSide (c : Cards C) {P : Γ → Tab (n+1)} (p : Tables.Named le_rfl C P)
    (b : Γ → Index (n+1)) (w : C.Term (fun γ => idx (b γ)))
    (η : Γ → Option (Points (n+1))) (z : C.Term (fun γ => idx (position (n+1) (η γ))))
    (d : Γ → Bool) (test : C.Bounded (fun γ => d γ = true)) :
    C.Code (fun γ => Cert (P γ) n 1 (Nat.add_comm ..)
      (bottom (n+1) (b γ,η γ,d γ))) :=
  Context.byBit (p := fun γ s => Cert (P γ) n 1 (Nat.add_comm ..)
      (bottom (n+1) (b γ,η γ,s))) test fun s =>
    cert n 1 (Nat.add_comm ..) c p (fun γ => bottom (n+1) (b γ,η γ,s))
      (bottomCode (c _ le_rfl) b w η z s)

def sides (c : Cards C) {P : Γ → Tab (n+1)} (p : Tables.Named le_rfl C P)
    (b : Γ → Index (n+1)) (w : C.Term (fun γ => idx (b γ)))
    {x : Γ → V (n+1)} (X : C.Ref x)
    (d : Γ → Bool) (test : C.Bounded (fun γ => d γ = true)) :
    C.Code (fun γ => Sides (P γ) (b γ) (view (x γ)) (d γ)) := by
  let k := c (n+1) le_rfl
  have z : C.Term (fun _ => idx (position (n+1) none)) :=
    k.term.congr fun _ => Subtype.ext (congrArg Ordinal.toZFSet (last_eq _).symm)
  let bit := oneSide c p b w (fun _ => none) z d test
  let i := C.last point
  let a := fun u : Γ × Points (n+1) => digit (view (x u.1)) u.2
  let first := oneSide (Cards.up c point) (p.up point) (fun u => b u.1)
    (w.up point) (fun u => some u.2) (lift le_rfl Prod.snd i.term)
    a ((i.inside (X.up point)).congr fun u => (digit_iff (view (x u.1)) u.2).symm)
  let body := (Codec.domain le_rfl k).each first
  refine (body.and bit).congr ?_
  intro γ
  exact ⟨fun h η => by cases η with | none => exact h.2 | some j => exact h.1 j,
    fun h => ⟨fun i => h (some i),h none⟩⟩

end Syntax
end Continuum.FiniteHeight.Tower
end
