module

public import Continuum.UpperSyntax

/-! # The full existential decoding formula and its semantics -/

@[expose] public section
namespace Continuum.Language.Decode
open Hereditary Cardinal Decoder Addresses
variable {Γ : Type 1} {C : Context Γ} {Q : Γ → Second}

noncomputable def lower (c : C.Ref (fun _ => M)) (d : C.Ref (fun _ => K))
    (q : Tables.Named le_rfl C Q) (b : Γ → Lambda) (w : C.Term (fun γ => l (b γ)))
    (n : Γ → ℕ) (r : C.Term (fun γ => nat (n γ))) (s : Bool)
    {T : Γ → Lower} (t : Trees.Named Packing.mk_le C T) :
    C.Code (fun γ => Recovers (Q γ) (b γ) (n γ) s (T γ)) := by
  let D := Codec.domain Packing.mk_le c
  let x := (C.last m).up m
  let y := (C.bind m).last m
  let d' := (d.up m).up m
  let c' := (c.up m).up m
  let t' := (t.up m).up m
  let q' := (q.up m).up m
  apply Context.threeAll
  intro i
  apply each₂ D
  let addr (z : Γ × Mu × Mu) (e : Bool) := Packing.request (b z.1,n z.1,s,i,z.2.1,z.2.2,e)
  let f := fun (z : (Γ × Mu) × Mu) (e : Bool) =>
    addr (z.1.1,z.1.2,z.2) e
  let check := t'.bit c' i (fun z => z.1.2) Prod.snd x y
  refine Context.byBit (p := fun z e => Certified (Q z.1.1) (f z e)) check (fun e => ?_)
  exact certified d' q' (fun z => f z e)
    (request d' (fun z => b z.1.1) ((w.up m).up m) (fun z => n z.1.1)
      ((r.up m).up m) s i (fun z => z.1.2) Prod.snd x.term y.term e)

theorem digit_iff (x : RealCode) (n : ℕ) :
    mem (nat n) (reals x).val ↔ digit x n = true := by
  rw [reals_mem]
  simp [digit]

noncomputable def oneSide (c : C.Ref (fun _ => M)) (d : C.Ref (fun _ => K))
    (q : Tables.Named le_rfl C Q) (b : Γ → Lambda) (w : C.Term (fun γ => l (b γ)))
    (x : Γ → RealCode) (X : C.Ref (fun γ => (reals (x γ)).val))
    (n : Γ → ℕ) (r : C.Ref (fun γ => nat (n γ))) (s : Bool) :
    C.Code (fun γ => ∃ T, Recovers (Q γ) (b γ) (n γ) s T ∧
      (s = digit (x γ) (n γ) → T.HasBranch)) := by
  let R := Trees.Rep Packing.mk_le
  let t := Trees.Named.fresh C Packing.mk_le
  let read := lower (c.extend R) (d.extend R) (q.extend R) (fun z => b z.1)
    (w.extend R) (fun z => n z.1) (r.term.extend R) s t
  let bit := (r.extend R).inside (X.extend R)
  let br := t.branch (c.extend R)
  apply Trees.someTree Packing.mk_le c
  apply read.and
  cases s
  · apply (bit.code.or br).congr
    intro z
    rw [digit_iff]
    cases digit _ _ <;> simp
  · apply (bit.neg.code.or br).congr
    intro z
    rw [digit_iff]
    cases digit _ _ <;> simp

def omega (C : Context Γ) : C.Term (fun _ => O) := by
  let t : (C.bind id).Bounded (fun z => Checks.Omega mem z.2) :=
    ⟨.omega none,fun z => by simp [Context.bind]⟩
  exact ⟨t.code.congr fun z => ⟨omega_eq,fun e => e.symm ▸ omega_valid⟩⟩

noncomputable def allSides (c : C.Ref (fun _ => M)) (d : C.Ref (fun _ => K))
    (q : Tables.Named le_rfl C Q) (b : Γ → Lambda) (w : C.Ref (fun γ => l (b γ)))
    (x : Γ → RealCode) (X : C.Ref (fun γ => (reals (x γ)).val))
    (o : C.Ref (fun _ => O)) :
    C.Code (fun γ => ∀ n s, ∃ T, Recovers (Q γ) (b γ) n s T ∧
      (s = digit (x γ) n → T.HasBranch)) := by
  let eachSide (s : Bool) := oneSide (C := C.bind nat) (Q := fun z => Q z.1)
    (c.up nat) (d.up nat) (q.up nat) (fun z => b z.1) (w.up nat).term
    (fun z => x z.1) (X.up nat) Prod.snd (C.last nat) s
  exact (Codec.naturals o).each (Context.boolAll (C := C.bind nat)
    (p := fun z s => ∃ T, Recovers (Q z.1) (b z.1) z.2 s T ∧
      (s = digit (x z.1) z.2 → T.HasBranch)) eachSide)

noncomputable def program (c : C.Ref (fun _ => M)) (d : C.Ref (fun _ => K))
    (a : Γ → Assembly.Key) (A : C.Ref (fun γ => (a γ).val))
    (b : Γ → Lambda) (w : C.Ref (fun γ => l (b γ)))
    (x : Γ → RealCode) (X : C.Ref (fun γ => (reals (x γ)).val))
    (o : C.Ref (fun _ => O)) :
    C.Code (fun γ => D (Assembly.unpack (a γ)) (b γ) (x γ)) := by
  let L := Tables.Rep Packing.mk_le
  let R := Tables.Rep (le_refl (ℵ_ 2))
  let E := C.extend L
  let F := E.extend R
  let p := (Tables.Named.fresh C Packing.mk_le).extend R
  let q := Tables.Named.fresh E (le_refl (ℵ_ 2))
  let c' := (c.extend L).extend R
  let d' := (d.extend L).extend R
  let key := encodes c' (fun z => a z.1.1) ((A.extend L).extend R) p
  let tb := tables c' d' p q
  let sides := allSides (C := F) c' d' q (fun z => b z.1.1) ((w.extend L).extend R)
    (fun z => x z.1.1) ((X.extend L).extend R) ((o.extend L).extend R)
  unfold D
  apply Tables.someTable Packing.mk_le c
  apply Tables.someTable le_rfl (d.extend L)
  exact key.and (tb.and sides)

abbrev Input := Assembly.Key × Lambda × RealCode
noncomputable def inputs : Context Input :=
  ⟨Assembly.Dec,fun z => Assembly.decArgs M K z.1.val (l z.2.1) (reals z.2.2).val⟩

noncomputable def compile :
    inputs.Code (fun z => D (Assembly.unpack z.1) z.2.1 z.2.2) := by
  let V := inputs.given (fun _ => O)
  apply (omega inputs).use
  exact program (C := V)
    ⟨some Assembly.Dec.m,fun _ => rfl⟩ ⟨some Assembly.Dec.k,fun _ => rfl⟩
    Prod.fst ⟨some Assembly.Dec.key,fun _ => rfl⟩
    (fun z => z.2.1) ⟨some Assembly.Dec.index,fun _ => rfl⟩
    (fun z => z.2.2) ⟨some Assembly.Dec.real,fun _ => rfl⟩
    ⟨none,fun _ => rfl⟩

/-- The single formula in the five slots used by Assembly.Correct.
Its only extra free slot in the bounded matrix is the witness. -/
noncomputable def formula : Existential Assembly.Dec := compile.formula

theorem formula_iff (a : Assembly.Key) (b : Lambda) (x : RealCode) :
    formula.holds (Assembly.decArgs M K a.val (ordinals b).val (reals x).val) ↔
      D (Assembly.unpack a) b x :=
  compile.correct (a,b,x)

end Continuum.Language.Decode
