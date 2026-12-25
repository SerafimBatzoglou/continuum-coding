module

public import Continuum.AddressSyntax
public import Continuum.TableSyntax
public import Continuum.TreeSyntax
public import Continuum.Decoder

/-! # Compiling the decoder up to and including a certified upper tree -/

@[expose] public section
namespace Continuum.Language.Decode
open Hereditary Cardinal Decoder Addresses
variable {Γ : Type 1} {C : Context Γ} {ρ : Cardinal.{0}} {h : ρ ≤ ℵ_ 2}

def each₂ {X : Type} {e : X → H} (D : C.Domain e) {p : Γ → X → X → Prop}
    (f : ((C.bind e).bind e).Code (fun z => p z.1.1 z.1.2 z.2)) :
    C.Code (fun γ => ∀ u v, p γ u v) :=
  D.each ((D.up e).each f)

noncomputable def read {P : Γ → Table ρ} (t : Tables.Named h C P)
    (c : C.Ref (fun _ => Codec.carrier h)) (b : Γ → Table.Address ρ)
    (addr : C.Term (fun γ => (Columns.target h (b γ)).bound))
    (v : Γ → Bool) (bit : C.Bounded (fun γ => v γ = true)) :
    C.Code (fun γ => (P γ).Read (b γ) (v γ)) := by
  let a := fun γ => (Columns.target h (b γ)).bound
  refine Context.byBit (p := fun γ d => (P γ).Read (b γ) d) bit (fun s => ?_)
  exact addr.use (Columns.tableRead h (c.keep a) b (C.known a)
    ((t.ref s).keep a) P (fun _ => s) (t.correct s))

theorem unpack (A : Assembly.Key) (i : Mu) :
    mem (m i) A.val ↔ i ∈ Assembly.unpack A := Iff.rfl

noncomputable def encodes (c : C.Ref (fun _ => M)) (a : Γ → Assembly.Key)
    (A : C.Ref (fun γ => (a γ).val)) {P : Γ → First} (p : Tables.Named Packing.mk_le C P) :
    C.Code (fun γ => Encodes (Assembly.unpack (a γ)) (P γ)) := by
  let d := Codec.domain Packing.mk_le c
  let x := (C.last m).up m
  let y := (C.bind m).last m
  let t := (p.up m).up m
  let a' := (A.up m).up m
  apply each₂ d
  apply Context.boolAll
  intro s
  let test := (base (fun z => z.1.2) Prod.snd x.term y.term s).memberIff a'
    (t.cell s (x := fun z => z.1.2) (y := Prod.snd) x y)
  exact test.congr fun z => iff_congr Iff.rfl
    (unpack (a z.1.1) (Packing.base (z.1.2,z.2,s)))

variable {P : Γ → First} {Q : Γ → Second}

noncomputable def tables (c : C.Ref (fun _ => M)) (d : C.Ref (fun _ => K))
    (p : Tables.Named Packing.mk_le C P) (q : Tables.Named le_rfl C Q) :
    C.Code (fun γ => ReadsTable (P γ) (Q γ)) := by
  let D := Codec.domain le_rfl d
  let x := (C.last k).up k
  let y := (C.bind k).last k
  let t := (p.up k).up k
  let u := (q.up k).up k
  let c' := (c.up k).up k
  apply each₂ D
  apply Context.boolAll
  intro s
  refine read t c' (fun z => Packing.cell (z.1.2,z.2,s))
    (cell c' (fun z => z.1.2) Prod.snd x.term y.term s)
    (fun z => decide (Q z.1.1 z.1.2 z.2 = some s)) ?_
  exact (u.cell s (x := fun z => z.1.2) (y := Prod.snd) x y).congr
    fun _ => decide_eq_true_iff.symm

noncomputable def upper (d : C.Ref (fun _ => K)) (q : Tables.Named le_rfl C Q)
    (j : Γ → Lambda) (w : C.Term (fun γ => l (j γ)))
    {U : Γ → Upper} (u : Trees.Named le_rfl C U) :
    C.Code (fun γ => ReadsTree (Q γ) (j γ) (U γ)) := by
  let D := Codec.domain le_rfl d
  let x := (C.last k).up k
  let y := (C.bind k).last k
  let t := (u.up k).up k
  let p := (q.up k).up k
  let d' := (d.up k).up k
  apply Context.threeAll
  intro i
  apply each₂ D
  exact read p d' (fun z => Packing.predicate (j z.1.1,i,z.1.2,z.2))
    (predicate d' (fun z => j z.1.1) ((w.up k).up k) i (fun z => z.1.2) Prod.snd x.term y.term)
    (fun z => (U z.1.1).bit i z.1.2 z.2) (t.bit d' i (fun z => z.1.2) Prod.snd x y)

noncomputable def certified (d : C.Ref (fun _ => K)) (q : Tables.Named le_rfl C Q)
    (j : Γ → Lambda) (w : C.Term (fun γ => l (j γ))) :
    C.Code (fun γ => Certified (Q γ) (j γ)) := by
  let R := Trees.Rep (le_refl (ℵ_ 2))
  let u := Trees.Named.fresh C (le_refl (ℵ_ 2))
  exact Trees.someTree le_rfl d (fun γ U => ReadsTree (Q γ) (j γ) U ∧ U.HasBranch)
    ((upper (d.extend R) (q.extend R) (fun z => j z.1) (w.extend R) u).and
      (u.branch (d.extend R)))

end Continuum.Language.Decode
