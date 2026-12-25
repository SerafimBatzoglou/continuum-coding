module

public import Continuum.TowerDecode

/-! # Positive computations of the local and global addresses -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal

variable {m i : ℕ}

namespace Syntax
open Tuple
variable {Γ : Type 1} {C : Context m Γ}

abbrev coord (h : i ≤ m) (x : Points i) := (Codec.ordinal (mono h)).val x
abbrev idx (x : Index m) := val (le_refl (base (m+1))) x
abbrev carrier (h : i ≤ m) := Codec.carrier (mono h)

def number (h : i ≤ m+1) (n : ℕ) :
    C.Term (fun _ => val (mono h) (Packing.nat (inf i) n)) :=
  (Context.Term.numeral C n).congr fun _ => by
    apply Subtype.ext
    apply congrArg Ordinal.toZFSet
    simp [Packing.nat]

def lift (h : i ≤ m) (x : Γ → Points i) (u : C.Term (fun γ => coord h (x γ))) :
    C.Term (fun γ => idx (Packing.lift ((mono h).trans (next m)) (x γ))) :=
  u.congr fun γ => Subtype.ext (congrArg Ordinal.toZFSet (Packing.lift_eq _ (x γ)).symm)

def tagCode (h : 1 ≤ m) (x : Γ → Points 1) (u : C.Term (fun γ => coord h (x γ))) (s : Bool) :
    C.Term (fun γ => coord h (tag (x γ,s))) :=
  let l := h.trans (Nat.le_succ _)
  ((Built.one (mono l) (inf 1) (fun _ => Packing.bit (inf 1) s)
    (number l s.toNat)).cons x u).rank

def tripleCode (h : i ≤ m+1) (x y : Γ → Points i)
    (u : C.Term (fun γ => val (mono h) (x γ))) (v : C.Term (fun γ => val (mono h) (y γ)))
    (s : Bool) : C.Term (fun γ => val (mono h) (triple i (x γ,y γ,s))) :=
  (((Built.one (mono h) (inf i) (fun _ => Packing.bit (inf i) s)
    (number h s.toNat)).cons y v).cons x u).rank

def cellCode (h : i+1 ≤ m) (c : C.Ref (fun _ => carrier (Nat.le_of_succ_le h)))
    (x y : Γ → Points (i+1)) (u : C.Term (fun γ => coord h (x γ)))
    (v : C.Term (fun γ => coord h (y γ))) (s : Bool) :
    C.Term (fun γ => (Columns.target (mono (Nat.le_of_succ_le h))
      (cell i (x γ,y γ,s))).bound) :=
  let l := h.trans (Nat.le_succ _)
  Tagged.shift (mono (Nat.le_of_succ_le h)) (mono l) (inf i) (succ i).symm c
    (fun γ => triple (i+1) (x γ,y γ,s)) (tripleCode l x y u v s)

def upperCode (c : C.Ref (fun _ => top m)) (j : Γ → Index m)
    (w : C.Term (fun γ => idx (j γ))) (k : Fin 3)
    (x y : Γ → Points m) (u : C.Term (fun γ => point (x γ))) (v : C.Term (fun γ => point (y γ))) :
    C.Term (fun γ => (Columns.target le_rfl (predicate m (j γ,k,x γ,y γ))).bound) := by
  let t := Built.one le_rfl (inf (m+1)) (fun γ => Packing.lift (next m) (y γ)) (lift le_rfl y v)
  let a := t.cons (fun γ => Packing.lift (next m) (x γ)) (lift le_rfl x u)
  let b := (a.cons (fun _ => Packing.three (inf (m+1)) k) (number le_rfl k.val)).cons j w
  exact Tagged.shift le_rfl le_rfl (inf m) (succ m).symm c _ b.rank

def globalCode (c : C.Ref (fun _ => top m)) (x : Γ → Index m)
    (u : C.Term (fun γ => idx (x γ))) :
    C.Term (fun γ => idx (index m (Packing.shift (inf m) (succ m).symm (x γ)))) :=
  (Tagged.shift le_rfl le_rfl (inf m) (succ m).symm c x u).congr fun _ =>
    Subtype.ext (congrArg Ordinal.toZFSet (index_eq _).symm)

def betweenCode (h : i ≤ m) (c : C.Ref (fun _ => top m))
    (j : Γ → Index m) (w : C.Term (fun γ => idx (j γ))) (k : Fin 3)
    (x y : Γ → Points i) (u : C.Term (fun γ => coord h (x γ)))
    (v : C.Term (fun γ => coord h (y γ))) (d : Bool) :
    C.Term (fun γ => idx (between h (j γ,k,x γ,y γ,d))) := by
  let f := Packing.lift ((mono h).trans (next m))
  let t := Built.one (C := C) le_rfl (inf (m+1)) (fun _ => Packing.bit (inf (m+1)) d)
    (number le_rfl d.toNat)
  let a := (t.cons (fun γ => f (y γ)) (lift h y v)).cons (fun γ => f (x γ)) (lift h x u)
  let b := (a.cons (fun _ => Packing.three (inf (m+1)) k) (number le_rfl k.val)).cons j w
  exact globalCode c _ b.rank

def bottomCode (c : C.Ref (fun _ => top m)) (b : Γ → Index m)
    (w : C.Term (fun γ => idx (b γ))) (η : Γ → Option (Points m))
    (z : C.Term (fun γ => idx (position m (η γ)))) (s : Bool) :
    C.Term (fun γ => idx (bottom m (b γ,η γ,s))) :=
  globalCode c (fun γ => triple (m+1) (b γ,position m (η γ),s))
    (tripleCode le_rfl b (fun γ => position m (η γ)) w z s)

end Syntax
end Continuum.FiniteHeight.Tower
end
