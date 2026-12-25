module

public import Continuum.OrdinalSum

/-! # Compiled address calculations for each occurrence of π or π_ρ -/

@[expose] public section
namespace Continuum.Language.Addresses
open Hereditary Cardinal Packing Tuple
variable {Γ : Type 1} {C : Context Γ}

theorem ml : (ℵ₁ : Cardinal.{0}) ≤ ℵ_ 3 := Packing.mk_le.trans kl_le

noncomputable abbrev m (x : Mu) := (Codec.ordinal Packing.mk_le).val x
noncomputable abbrev k (x : Kappa) := (Codec.ordinal (le_refl (ℵ_ 2))).val x
noncomputable abbrev l (x : Lambda) := (ordinals x).val

variable {ρ η : Cardinal.{0}}

theorem number_eq (h : ρ ≤ ℵ_ 3) (inf : ℵ₀ ≤ ρ) (n : ℕ) :
    Hereditary.nat n = val h (Packing.nat inf n) := by
  apply Subtype.ext
  apply congrArg Ordinal.toZFSet
  simp [Packing.nat]

noncomputable def flag (C : Context Γ) (h : ρ ≤ ℵ_ 3) (inf : ℵ₀ ≤ ρ) (s : Bool) :
    C.Term (fun _ => val h (bit inf s)) :=
  (Context.Term.numeral C s.toNat).congr fun _ => number_eq h inf _

noncomputable def trit (C : Context Γ) (h : ρ ≤ ℵ_ 3) (inf : ℵ₀ ≤ ρ) (s : Fin 3) :
    C.Term (fun _ => val h (three inf s)) :=
  (Context.Term.numeral C s.val).congr fun _ => number_eq h inf _

noncomputable def raise (h : ρ ≤ η) (s : η ≤ ℵ_ 3)
    (x : Γ → Index ρ) (u : C.Term (fun γ => val (h.trans s) (x γ))) :
    C.Term (fun γ => val s (Packing.lift h (x γ))) :=
  u.congr fun γ => Subtype.ext (congrArg Ordinal.toZFSet (lift_eq h (x γ)).symm)

noncomputable def tag (x : Γ → Mu) (u : C.Term (fun γ => m (x γ))) (s : Bool) :
    C.Term (fun γ => m (Packing.tag (x γ,s))) :=
  ((Built.one ml bm (fun _ => bit bm s) (flag C ml bm s)).cons x u).rank

noncomputable def base (x y : Γ → Mu) (u : C.Term (fun γ => m (x γ)))
    (v : C.Term (fun γ => m (y γ))) (s : Bool) :
    C.Term (fun γ => m (Packing.base (x γ,y γ,s))) :=
  (((Built.one ml bm (fun _ => bit bm s) (flag C ml bm s)).cons y v).cons x u).rank

noncomputable def cell (c : C.Ref (fun _ => M))
    (x y : Γ → Kappa) (u : C.Term (fun γ => k (x γ))) (v : C.Term (fun γ => k (y γ)))
    (s : Bool) :
    C.Term (fun γ => (Columns.target Packing.mk_le (Packing.cell (x γ,y γ,s))).bound) := by
  let t := ((Built.one kl_le bk (fun _ => bit bk s) (flag C kl_le bk s)).cons y v).cons x u
  exact Tagged.shift Packing.mk_le kl_le bm succ_mu.symm c _ t.rank

noncomputable def predicate (c : C.Ref (fun _ => K))
    (j : Γ → Lambda) (w : C.Term (fun γ => l (j γ))) (i : Fin 3)
    (x y : Γ → Kappa) (u : C.Term (fun γ => k (x γ))) (v : C.Term (fun γ => k (y γ))) :
    C.Term (fun γ => (Columns.target le_rfl (Packing.predicate (j γ,i,x γ,y γ))).bound) := by
  let t := Built.one le_rfl bl (fun γ => Packing.lift kl_le (y γ)) (raise kl_le le_rfl y v)
  let a := t.cons (fun γ => Packing.lift kl_le (x γ)) (raise kl_le le_rfl x u)
  let b := (a.cons (fun _ => three bl i) (trit C le_rfl bl i)).cons j w
  exact Tagged.shift le_rfl le_rfl bk succ_two.symm c _ b.rank

noncomputable def request (c : C.Ref (fun _ => K))
    (b : Γ → Lambda) (w : C.Term (fun γ => l (b γ)))
    (n : Γ → ℕ) (z : C.Term (fun γ => Hereditary.nat (n γ))) (s : Bool) (i : Fin 3)
    (x y : Γ → Mu) (u : C.Term (fun γ => m (x γ))) (v : C.Term (fun γ => m (y γ)))
    (d : Bool) :
    C.Term (fun γ => l (Packing.request (b γ,n γ,s,i,x γ,y γ,d))) := by
  let t := Built.one le_rfl bl (fun _ => bit bl d) (flag C le_rfl bl d)
  let r := t.cons (fun γ => Packing.lift ml (y γ)) (raise ml le_rfl y v)
  let a := r.cons (fun γ => Packing.lift ml (x γ)) (raise ml le_rfl x u)
  let q := a.cons (fun _ => three bl i) (trit C le_rfl bl i)
  let g := q.cons (fun _ => bit bl s) (flag C le_rfl bl s)
  let t' := g.cons (fun γ => Packing.nat bl (n γ))
    (z.congr fun γ => number_eq le_rfl bl (n γ))
  let raw := Tagged.shift le_rfl le_rfl bk succ_two.symm c _ (t'.cons b w).rank
  apply raw.congr
  intro γ
  exact Subtype.ext (congrArg Ordinal.toZFSet
    (request_eq (b γ,n γ,s,i,x γ,y γ,d)).symm)

end Continuum.Language.Addresses
