module

public import Continuum.HeightSum
public import Continuum.AllPowers

/-! # Local table addresses and global tree addresses for the finite tower -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal

variable {m i : ℕ}

open Function.Embedding

theorem inf (i) : ℵ₀ ≤ base i := aleph0_le_aleph _

theorem next (i) : base i ≤ base (i+1) := mono (Nat.le_succ _)

def tag : Points 1 × Bool ↪ Points 1 :=
  let A := Packing.coord (inf 1)
  (prodMap (Function.Embedding.refl _) (Packing.bit (inf 1))).trans (A.pair A).rank

def triple (i) : Points i × Points i × Bool ↪ Points i :=
  let A := Packing.coord (inf i)
  (prodMap (Function.Embedding.refl _) (prodMap (Function.Embedding.refl _) (Packing.bit (inf i)))).trans (A.pair (A.pair A)).rank

def cell (i) : Points (i+1) × Points (i+1) × Bool ↪ Table.Address (base i) :=
  (triple (i+1)).trans (Packing.shift (inf i) (succ i).symm)

def predicate (m) : Index m × Fin 3 × Points m × Points m ↪ Table.Address (base m) :=
  let A := Packing.coord (inf (m+1))
  let f := Packing.lift (next m)
  (prodMap (Function.Embedding.refl _) (prodMap (Packing.three (inf (m+1))) (prodMap f f))).trans
    ((A.pair (A.pair (A.pair A))).rank.trans (Packing.shift (inf m) (succ m).symm))

def index (m) : Table.Address (base m) ↪ Index m :=
  (subtype _).trans (Packing.lift (succ m).le)

theorem index_eq (x : Table.Address (base m)) :
    Continuum.Index.rank (index m x) = Continuum.Index.rank x.val :=
  Packing.lift_eq (succ m).le _

def between (h : i ≤ m) : Index m × Fin 3 × Points i × Points i × Bool ↪ Index m :=
  let A := Packing.coord (inf (m+1))
  let f := Packing.lift ((mono h).trans (next m))
  let g := prodMap (Function.Embedding.refl (Index m)) (prodMap (Packing.three (inf (m+1)))
    (prodMap f (prodMap f (Packing.bit (inf (m+1))))))
  g.trans (((A.pair (A.pair (A.pair (A.pair A)))).rank.trans
    (Packing.shift (inf m) (succ m).symm)).trans (index m))

/-- Points below K occupy the first K positions. The extra position is K itself. -/
def last (m) : Index m :=
  Continuum.Index.ofOrd (base m).ord (ord_strictMono (strict (Nat.lt_succ_self m)))

theorem last_eq (m) : Continuum.Index.rank (last m) = (base m).ord :=
  Continuum.Index.rank_ofOrd _

def position (m) : Option (Points m) ↪ Index m where
  toFun p := match p with
    | none => last m
    | some i => Packing.lift (next m) i
  inj' := by
    have ne (i : Points m) : Packing.lift (next m) i ≠ last m := by
      intro e
      have h := congrArg Continuum.Index.rank e
      rw [Packing.lift_eq,last_eq] at h
      exact (Continuum.Index.rank_lt i).ne h
    rintro (_|i) (_|j) e
    · rfl
    · exact (ne j e.symm).elim
    · exact (ne i e).elim
    · exact congrArg some ((Packing.lift (next m)).injective e)

def bottom (m) : Index m × Option (Points m) × Bool ↪ Index m :=
  let f := prodMap (Function.Embedding.refl (Index m))
    (prodMap (position m) (Function.Embedding.refl Bool))
  f.trans (((triple (m+1)).trans (Packing.shift (inf m) (succ m).symm)).trans (index m))

end Continuum.FiniteHeight.Tower
end
