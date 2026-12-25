module

public import Continuum.TowerAddress

/-! # One stack of tables for all requests in the graph -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal

variable {m i : ℕ}

namespace Syntax
open Tuple
variable {Γ : Type 1} {C : Context m Γ}

abbrev Cards (C : Context m Γ) := ∀ i, (h : i ≤ m) → C.Ref (fun _ => carrier h)

variable {X : Type}

def Cards.extend (a : Cards C) (R : V m → V m → X → Prop) : Cards (C.extend R) :=
  fun i h => (a i h).extend R

def Cards.up (a : Cards C) (e : X → V m) : Cards (C.bind e) :=
  fun i h => (a i h).up e

def each₂ {X : Type} {e : X → V m} (D : C.Domain e) {p : Γ → X → X → Prop}
    (f : ((C.bind e).bind e).Code (fun z => p z.1.1 z.1.2 z.2)) :
    C.Code (fun γ => ∀ u v, p γ u v) :=
  D.each ((D.up e).each f)

def read {ρ : Cardinal.{0}} {h : ρ ≤ base m} {P : Γ → Table ρ} (t : Tables.Named h C P)
    (c : C.Ref (fun _ => Codec.carrier h)) (b : Γ → Table.Address ρ)
    (addr : C.Term (fun γ => (Columns.target h (b γ)).bound))
    (v : Γ → Bool) (bit : C.Bounded (fun γ => v γ = true)) :
    C.Code (fun γ => (P γ).Read (b γ) (v γ)) := by
  let a := fun γ => (Columns.target h (b γ)).bound
  refine Context.byBit (p := fun γ d => (P γ).Read (b γ) d) bit (fun s => ?_)
  exact addr.use (Columns.tableRead h (c.keep a) b (C.known a)
    ((t.ref s).keep a) P (fun _ => s) (t.correct s))

def encodes (h : 1 ≤ m) (c : C.Ref (fun _ => carrier h))
    {a : Γ → V m} (A : C.Ref a) {P : Γ → Tab 1} (p : Tables.Named (mono h) C P) :
    C.Code (fun γ => Encodes ((Codec.ordinal (mono h)).view (a γ)) (P γ)) := by
  let D := Codec.domain (mono h) c
  let l := coord h
  let x := (C.last l).up l
  let y := (C.bind l).last l
  let t := (p.up l).up l
  let z := (A.up l).up l
  apply each₂ D
  apply Context.boolAll
  intro s
  let f := tripleCode (C := (C.bind l).bind l) (h.trans (Nat.le_succ _)) (fun p => p.1.2) Prod.snd
    x.term y.term s
  let g := t.cell s (x := fun p => p.1.2) (y := Prod.snd) x y
  exact (f.memberIff z g).congr fun _ => iff_congr Iff.rfl Iff.rfl

def step (h : i+1 ≤ m) (c : Cards C) {P : Γ → Tab i} {Q : Γ → Tab (i+1)}
    (p : Tables.Named (mono (Nat.le_of_succ_le h)) C P) (q : Tables.Named (mono h) C Q) :
    C.Code (fun γ => Step (P γ) (Q γ)) := by
  let D := Codec.domain (mono h) (c _ h)
  let l := coord h
  let x := (C.last l).up l
  let y := (C.bind l).last l
  let t := (p.up l).up l
  let u := (q.up l).up l
  let c' := ((c i (Nat.le_of_succ_le h)).up l).up l
  apply each₂ D
  apply Context.boolAll
  intro s
  refine read t c' (fun z => cell i (z.1.2,z.2,s))
    (cellCode h c' (fun z => z.1.2) Prod.snd x.term y.term s)
    (fun z => decide (Q z.1.1 z.1.2 z.2 = some s)) ?_
  exact (u.cell s (x := fun z => z.1.2) (y := Prod.snd) x y).congr
    fun _ => decide_eq_true_iff.symm

def supply (n : ℕ) {Γ : Type 1} {C : Context m Γ}
    (h : n+1 ≤ m) (c : Cards C) {a : Γ → V m} (A : C.Ref a)
    {Q : Γ → Tab (n+1)} (q : Tables.Named (mono h) C Q) :
    C.Code (fun γ => Supply ((Codec.ordinal (mono (show 1 ≤ m by omega))).view (a γ))
      n (Q γ)) := by
  cases n with
  | zero => exact encodes h (c _ h) A q
  | succ n =>
    let t := Nat.le_of_succ_le h
    let R := Tables.Rep (mono t)
    let p := Tables.Named.fresh C (mono t)
    let c' := Cards.extend c R
    let key := (Codec.ordinal (mono (show 1 ≤ m by omega))).view
    exact Tables.someTable (mono t) (c _ t)
      (fun γ P => Supply (key (a γ)) n P ∧ Step P (Q γ))
      ((supply n t c' (A.extend R) p).and (step h c' p (q.extend R)))

end Syntax
end Continuum.FiniteHeight.Tower
end
