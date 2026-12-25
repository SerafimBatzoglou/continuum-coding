module

public import Continuum.Restrict
public import Continuum.HeightRank

/-! # Recovering the relation on K using its canonical tuple ranks -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Pointed
open Cardinal Language Template
variable {m : ℕ} {Γ : Type 1} {C : Context m Γ}
variable {a b d : Γ → V m}

def Q (r : V m) (i j : Points m) := Checks.Link mem r (point i) (point j)

theorem Q_onto : Function.Surjective (Q (m := m)) :=
  let c := Codec.ordinal (le_refl (base m))
  c.relation_onto c

def domain (k : C.Ref (fun _ => top m)) : C.Domain point :=
  ⟨top m,k,fun _ => ⟨in_top,by rintro ⟨i,rfl⟩; exact point_top i⟩⟩

def named (k : C.Ref (fun _ => top m)) (r : C.Ref a) (s : C.Ref b) :
    C.Code (fun γ => Q (a γ) = relation (view (b γ))) := by
  let i := (C.last point).up point
  let j := (C.bind point).last point
  let h := mono (Nat.le_succ m)
  let D := (C.bind point).bind point
  let t := (Tuple.Built.one (C := D) h (aleph0_le_aleph _) (fun z => z.2) j.term).cons
    (fun z => z.1.2) i.term
  let f := t.rank.memberIff ((s.up point).up point) (((r.up point).up point).link i j)
  refine ((domain k).each (((domain k).up point).each f)).congr ?_
  intro γ
  exact ⟨fun u => funext fun x => funext fun y => propext (u x y),
    fun e x y => Iff.of_eq (congrFun (congrFun e x) y)⟩

end Continuum.FiniteHeight.Pointed
end
