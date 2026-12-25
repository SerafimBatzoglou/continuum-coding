module

public import Continuum.Source

/-! # Membership formulas for the vertices and edges of the source -/

@[expose] public section
namespace Continuum.Language.Source
open Hereditary Pattern Block Context.Term

variable {Γ : Type 1} {C : Context Γ} {s : Γ → H} {i j l : Γ → ℕ}

noncomputable def lengthCode (t : C.Ref s) (i : Γ → ℕ) (I : C.Ref (fun γ => nat (i γ))) :
    C.Term (fun γ => nat ((spine (seq (s γ))).len (i γ))) := by
  let bit := (I.inside t).both.congr (q := fun γ => seq (s γ) (i γ) = true)
    fun γ => (seq_iff _ _).symm
  let b := bit.cases (numeral C 1) (numeral C 0)
  let e := (numeral C 5).plus ((numeral C 2).times I.term)
  have v : C.Term (fun γ => nat ((seq (s γ) (i γ)).toNat)) :=
    b.congr fun γ => by cases h : seq (s γ) (i γ) <;> simp
  exact e.plus v

noncomputable def place (o : C.Ref (fun _ => O))
    (I : C.Term (fun γ => nat (i γ))) (J : C.Term (fun γ => nat (j γ))) :
    C.Term (fun γ => nat (label (i γ) (j γ))) :=
  (I.pairNat J o).plus (numeral C 2)

noncomputable def pointCode (o : C.Ref (fun _ => O)) (t : C.Ref s)
    (I : C.Term (fun γ => nat (i γ))) :
    C.Code (fun γ => Point (seq (s γ)) (i γ)) := by
  let d := Codec.naturals o
  let n := (C.last nat).up nat
  let p := (C.bind nat).last nat
  let len := lengthCode ((t.up nat).up nat) (fun z => z.1.2) n
  let loc := place ((o.up nat).up nat) n.term p.term
  let test := (p.term.natLt len).and (loc.natEq ((I.up nat).up nat))
  exact d.someOf ((d.up nat).someOf test.yes)

noncomputable def active (o : C.Ref (fun _ => O)) (t : C.Ref s)
    (I : C.Term (fun γ => nat (i γ))) :
    C.Code (fun γ => Active (serial (seq (s γ))) (i γ)) :=
  ((I.natEq (numeral C 0)).yes.or
    ((I.natEq (numeral C 1)).yes.or (pointCode o t I))).congr
    fun _ => (active_iff _ _).symm

noncomputable def around (o : C.Ref (fun _ => O)) (t : C.Ref s)
    (I : C.Term (fun γ => nat (i γ))) (J : C.Term (fun γ => nat (j γ))) :
    C.Code (fun γ => Around (seq (s γ)) (i γ) (j γ)) := by
  let d := Codec.naturals o
  let n := (C.last nat).up nat
  let p := (C.bind nat).last nat
  let D := (C.bind nat).bind nat
  let len := lengthCode ((t.up nat).up nat) (fun z => z.1.2) n
  let w := (o.up nat).up nat
  let loc := place w n.term p.term
  let q := p.term.plus (numeral D 1)
  let endpt := (J.up nat).up nat
  let after := (q.natLt len).and ((place w n.term q).natEq endpt)
  let wrap := (q.natEq len).and ((place w n.term (numeral D 0)).natEq endpt)
  let test := (p.term.natLt len).and ((loc.natEq ((I.up nat).up nat)).and (after.or wrap))
  exact d.someOf ((d.up nat).someOf test.yes)

noncomputable def along (o : C.Ref (fun _ => O))
    (I : C.Term (fun γ => nat (i γ))) (J : C.Term (fun γ => nat (j γ))) :
    C.Code (fun γ => Along (i γ) (j γ)) := by
  let D := C.bind nat
  let n := (C.last nat).term
  let a := place (o.up nat) n (numeral D 0)
  let b := place (o.up nat) (n.plus (numeral D 1)) (numeral D 0)
  exact (Codec.naturals o).someOf ((a.natEq (I.up nat)).and (b.natEq (J.up nat))).yes

noncomputable def adjacent (o : C.Ref (fun _ => O)) (t : C.Ref s)
    (I : C.Term (fun γ => nat (i γ))) (J : C.Term (fun γ => nat (j γ))) :
    C.Code (fun γ => Adj (seq (s γ)) (i γ) (j γ)) :=
  (around o t I J).or ((around o t J I).or ((along o I J).or (along o J I)))

noncomputable def edge (o : C.Ref (fun _ => O)) (t : C.Ref s)
    (I : C.Term (fun γ => nat (i γ))) (J : C.Term (fun γ => nat (j γ)))
    (L : C.Term (fun γ => nat (l γ))) :
    C.Code (fun γ => Edge (serial (seq (s γ))) (pattern (seq (s γ))) (i γ) (j γ) (l γ)) := by
  let distinct := (I.natEq J).no.and ((I.natEq L).no.and (J.natEq L).no)
  let a := (I.natEq (numeral C 1)).yes.and (adjacent o t J L)
  let b := (J.natEq (numeral C 1)).yes.and (adjacent o t I L)
  let c := (L.natEq (numeral C 1)).yes.and (adjacent o t I J)
  let hub := (I.natEq (numeral C 0)).yes.or ((J.natEq (numeral C 0)).yes.or
    ((L.natEq (numeral C 0)).yes.or (a.or (b.or c))))
  exact ((active o t I).and ((active o t J).and ((active o t L).and
    (distinct.and hub)))).congr fun γ => (edge_iff (seq (s γ)) (i γ) (j γ) (l γ)).symm

end Continuum.Language.Source
