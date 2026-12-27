import OmegaAD.Codes

noncomputable section
namespace OmegaAD.Logic
open Continuum Value Pattern
variable {Γ : Type} {C : Context Γ} {s t : Γ → I} {m n : Γ → ℕ}

namespace Term
def lengthT (x : Term arithmetic C s) :
    Term arithmetic C (fun a => Pattern.length (s a)) where
  graph := by
    intro Δ B π h u z
    let X := x.shift h
    let Z := z.term (g := arithmetic)
    let k := X.eqT (numeral arithmetic B 0)
    let f := Fact.either (Fact.both k (Z.eqT X.succ)) (Fact.both (Fact.not k) (Z.eqT X))
    apply Fact.change f
    intro a
    simp only [Function.comp_apply,Pattern.length]
    split <;> simp_all

def uT (a : Term arithmetic C s) (b : Term arithmetic C (fun x => nat (n x)))
    (c : Term arithmetic C t) :
    Test arithmetic C (fun w x => U (Forcing.fromRows w.A) (s x) (n x) (t x)) :=
  ((numeral _ C 6).ixT (a.ixT (b.ixT c))).cert

def ordT (a : Term arithmetic C s) (b : Term arithmetic C (fun x => nat (n x)))
    (c : Term arithmetic C (fun x => nat (m x))) :
    Test arithmetic C (fun w x => orderProbe (Forcing.fromRows w.A) (s x) (n x) (m x)) :=
  (a.plus 1).quadT (a.plus 3) (a.plus 4) (a.jumpT ((b.slotT c).nplus 5))

def mapsT (a : Term arithmetic C s) :
    Test arithmetic C (fun w x => maps (Forcing.fromRows w.A) (s x)) := by
  unfold maps
  apply Test.and
  · apply Test.and
    · apply Test.allNat
      apply Test.ex
      exact a.nup.up.uT (n := fun x : (Γ × ℕ) × I => x.1.2) (number arithmetic C).up (last arithmetic C.addNat)
    · apply Test.all
      apply ((last arithmetic C).lt a.up.lengthT).imp
      apply Test.exNat
      exact a.up.nup.uT (n := fun x : (Γ × I) × ℕ => x.2) (number arithmetic C.addVar) (last arithmetic C).nup
  · apply Test.allNat
    apply Test.all
    let i := last arithmetic C.addNat
    exact (a.nup.up.uT (n := fun x : (Γ × ℕ) × I => x.1.2) (number arithmetic C).up i).imp
      (i.lt a.nup.up.lengthT)

def compareT (a : Term arithmetic C s) :
    Test arithmetic C (fun w x => comparison (Forcing.fromRows w.A) (s x)) := by
  unfold comparison
  apply Test.allNat
  apply Test.allNat
  apply Test.all
  apply Test.all
  let A := a.nup.nup.up.up
  let n := (number arithmetic C).nup.up.up
  let m := (number arithmetic C.addNat).up.up
  let i := (last arithmetic C.addNat.addNat).up
  let j := last arithmetic C.addNat.addNat.addVar
  apply ((A.uT (n := fun x : (((Γ × ℕ) × ℕ) × I) × I => x.1.1.1.2) n i).and (A.uT (n := fun x : (((Γ × ℕ) × ℕ) × I) × I => x.1.1.2) m j)).imp
  apply Test.and
  · let e := Fact.change (n.eqT m) (fun _ => nat.injective.eq_iff)
    let z := A.eqT (numeral arithmetic _ 0)
    exact Fact.both (Fact.implies e (i.eqT j)) (Fact.implies (i.eqT j) (Fact.either z e))
  · exact (A.ordT (n := fun x : (((Γ × ℕ) × ℕ) × I) × I => x.1.1.1.2) (m := fun x : (((Γ × ℕ) × ℕ) × I) × I => x.1.1.2) n m).bi (i.lt j)
end Term

def codesT (C : Context Γ) : Test arithmetic C (fun w _ => codes (Forcing.fromRows w.A)) := by
  unfold codes
  apply Test.all
  let a := Term.last arithmetic C
  exact a.start.imp (a.mapsT.and a.compareT)

end OmegaAD.Logic
