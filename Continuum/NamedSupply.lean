import Continuum.ComposedPreparation

/-! # Recovery and uniqueness for all new table names in the tower -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

open StationaryName
open FiniteHeight (mono strict succ)
open FiniteHeight.Tower (inf regular)
variable {H : Arithmetic (base i) (base (i+1))}
    {U : Stems m (i+1) P} {X : Cells (i+1) P} {W : Cells m P}

open Iteration.Final (reads Same selectKey row)
open FiniteHeight.Tower (triple cell bottom)

def EqualCells (p : P) (X Y : Cells i P) :=
  ∀ u v b, Same p (X u v b) (Y u v b)

theorem hit_same {X Y : Cells i P} (h : EqualCells p X Y) (a b) : Same p (hit X a b) (hit Y a b) := by
  intro q l
  constructor
  · intro m r d
    obtain ⟨s,k,c,g,v⟩ := m r d
    exact ⟨s,k,c,g,fun t e j n => (h _ _ _ t (e.trans (k.trans (d.trans l)))).mp (v t e j n)⟩
  · intro m r d
    obtain ⟨s,k,c,g,v⟩ := m r d
    exact ⟨s,k,c,g,fun t e j n => (h _ _ _ t (e.trans (k.trans (d.trans l)))).mpr (v t e j n)⟩

theorem equal_function {X Y : Cells i P} (h : EqualCells p X Y) (f : Functional Y p) :
    Functional X p :=
  fun q l u v b d x y => f q l u v b d ((h u v b q l).mp x) ((h u v d q l).mp y)

def keyName (X : Cells 1 P) : Points 1 → Value P :=
  Function.extend (triple 1) (fun u => X u.1 u.2.1 u.2.2) (fun _ => ⊥)

theorem key_cell (X : Cells 1 P) (u v b) : keyName X (triple 1 (u,v,b)) = X u v b :=
  (triple 1).injective.extend_apply _ _ _

def Recovered (p : P) (y : Points 1 → Value P) (X : Cells (i+1) P) :=
  ∀ Z, supply y i Z p ↔ EqualCells p Z X

theorem base_recovery {X : Cells 1 P} {y : Points 1 → Value P} (f : Functional X p)
    (h : ∀ l, Same p (y l) (keyName X l)) : Recovered p y X := by
  have eq (u v b) : Same p (y (triple 1 (u,v,b))) (X u v b) := by
    have e := h (triple 1 (u,v,b))
    rwa [key_cell] at e
  intro Z
  rw [supply]
  exact ⟨fun m u v b q l => (m.2 u v b q l).trans (eq u v b q l),
    fun m => ⟨equal_function m f,fun u v b q l => (m u v b q l).trans (eq u v b q l).symm⟩⟩

theorem Recovered.next {y : Points 1 → Value P} {Y : Cells (i+2) P}
    (a : Recovered p y X) (f : Functional Y p) (t : Table.Decodes X (lowerName Y))
    (points : AllPoints P) : Recovered p y Y := by
  intro Z
  rw [supply]
  constructor
  · rintro ⟨_,V,h,k⟩ u v b
    apply (local_reads _ _ _ ?_).mp (k u v b)
    intro d
    have m := hit_same ((a V).mp h) (cell (i+1) (u,v,b)) d
    rwa [t.exact (regular i) (points _ (regular i)),lower_slot] at m
  · intro m
    refine ⟨equal_function m f,X,(a X).mpr (fun _ _ _ _ _ => Iff.rfl),fun u v b => ?_⟩
    apply (local_reads _ _ _ ?_).mpr (m u v b)
    intro d
    rw [t.exact (regular i) (points _ (regular i)),lower_slot]
    exact fun _ _ => Iff.rfl

def Complete (p : P) (y : Points 1 → Value P) : ∀ n, Cells n P → Prop
  | 0,_ => False
  | _+1,W => Recovered p y W

theorem Built.recover (b : Built P W H X U)
    (points : AllPoints P) {y : Points 1 → Value P} (a : Recovered p y X) :
    Complete p y m W := by
  induction b with
  | top t d => exact a
  | next l b t d s ih => exact ih (a.next (b.functional _) d points)

end Continuum.Preparation
end
