module

public import Continuum.Packing
public import Continuum.Hereditary

/-! # The five concrete address maps of the paired-bit construction -/

@[expose] public section
namespace Continuum.Packing
open Cardinal Function.Embedding

theorem mk_le : (ℵ₁ : Cardinal.{0}) ≤ ℵ_ 2 := Hereditary.aleph12.le
theorem kl_le : (ℵ_ 2 : Cardinal.{0}) ≤ ℵ_ 3 :=
  (Order.le_succ _).trans_eq Hereditary.succ_two

theorem bm : (ℵ₀ : Cardinal.{0}) ≤ ℵ₁ := regular_mu.unct.le
theorem bk : (ℵ₀ : Cardinal.{0}) ≤ ℵ_ 2 := regular_kappa.unct.le
theorem bl : (ℵ₀ : Cardinal.{0}) ≤ ℵ_ 3 := bk.trans kl_le

noncomputable section

/-- π(i,s), the position for a positive test of the value s. -/
def tag : Mu × Bool ↪ Mu :=
  let A := coord bm
  (prodMap (Function.Embedding.refl _) (bit bm)).trans (A.pair A).rank

/-- π(u,v,s), the bit of the key encoding the first table. -/
def base : Mu × Mu × Bool ↪ Mu :=
  let A := coord bm
  (prodMap (Function.Embedding.refl _) (prodMap (Function.Embedding.refl _) (bit bm))).trans (A.pair (A.pair A)).rank

/-- π_μ(u,v,s), the address in the first table of a second-table bit. -/
def cell : Kappa × Kappa × Bool ↪ Table.Address ℵ₁ :=
  let A := coord bk
  (prodMap (Function.Embedding.refl _) (prodMap (Function.Embedding.refl _) (bit bk))).trans
    ((A.pair (A.pair A)).rank.trans (shift bm succ_mu.symm))

/-- π_κ(j,k,u,v), the address in the second table of an upper tree bit. -/
def predicate : Lambda × Fin 3 × Kappa × Kappa ↪ Table.Address (ℵ_ 2) :=
  let A := coord bl
  let f := Packing.lift kl_le
  (prodMap (Function.Embedding.refl _) (prodMap (three bl) (prodMap f f))).trans
    ((A.pair (A.pair (A.pair A))).rank.trans (shift bk Hereditary.succ_two.symm))

abbrev Request := Lambda × ℕ × Bool × Fin 3 × Mu × Mu × Bool

/-- π_κ(b,n,s,k,u,v,d), the index of the tree requested to certify d. -/
def requestAddress : Request ↪ Table.Address (ℵ_ 2) :=
  let A := coord bl
  let f := Packing.lift (mk_le.trans kl_le)
  (prodMap (Function.Embedding.refl _) (prodMap (nat bl) (prodMap (bit bl) (prodMap (three bl)
    (prodMap f (prodMap f (bit bl))))))).trans
      ((A.pair (A.pair (A.pair (A.pair (A.pair (A.pair A)))))).rank.trans
        (shift bk Hereditary.succ_two.symm))

def index : Table.Address (ℵ_ 2) ↪ Lambda :=
  (subtype _).trans (Packing.lift Hereditary.succ_two.le)

def request : Request ↪ Lambda := requestAddress.trans index

theorem request_eq (x : Request) :
    Index.rank (request x) = Index.rank (requestAddress x).val := by
  exact lift_eq Hereditary.succ_two.le _

theorem request_range (x : Request) :
    (ℵ_ 2 : Cardinal.{0}).ord ≤ Index.rank (request x) := by
  rw [request_eq]
  exact (requestAddress x).property

end
end Continuum.Packing
