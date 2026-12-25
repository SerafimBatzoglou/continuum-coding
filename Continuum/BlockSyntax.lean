module

public import Continuum.MoveSyntax

/-! # From the local tree checks to a single formula for absence of copies -/

@[expose] public section
namespace Continuum.Language.Block
open Hereditary Addresses Pattern

variable {Γ : Type 1} {C : Context Γ} {t r s f a p w : Γ → H}

noncomputable def step (o : C.Ref (fun _ => O)) (d : C.Ref (fun _ => K))
    (T : C.Ref t) (W : C.Ref w) (F : C.Ref f) (A : C.Ref a) :
    C.Code (fun γ => Step (Active (Source.serial (seq (t γ)))) (w γ) (f γ) (a γ)) := by
  let I := C.last nat
  let U := (C.bind nat).last k
  let D := (C.bind nat).bind k
  let G := (D.last id).up id
  let B := (D.bind id).last id
  let present := ((((W.up nat).up k).up id).up id).link G B
  let below := B.inside ((((A.up nat).up k).up id).up id)
  let n := nextCode (i := fun z => z.1.1.1.2) (u := fun z => z.1.1.2)
    ((((o.up nat).up k).up id).up id) ((((d.up nat).up k).up id).up id)
    ((((F.up nat).up k).up id).up id) (((I.up k).up id).up id) ((U.up id).up id) G
  let all := ((kap d).up nat).each (Context.any (Context.any (present.and (below.and n)).code))
  let act := Source.active (i := Prod.snd) (o.up nat) (T.up nat) I.term
  exact (Codec.naturals o).someOf (act.and all)

noncomputable def move (o : C.Ref (fun _ => O)) (c : C.Ref (fun _ => M))
    (d : C.Ref (fun _ => K)) (T : C.Ref t) (S : C.Ref s)
    (δ : Γ → Mu) (x : C.Ref (fun γ => m (δ γ))) (R : C.Ref r)
    (W : C.Ref w) (P : C.Ref p) :
    C.Code (fun γ => ∃ F α, Checks.Pair mem (p γ) F α ∧
      (Conflict (Different (r γ)) F ∨
       Failure (Edge (Source.serial (seq (t γ))) (pattern (seq (t γ))))
         (Test.lowEdges (Data.entries (s γ)) (δ γ)) F ∨
       Step (Active (Source.serial (seq (t γ)))) (w γ) F α)) := by
  let F := (C.last id).up id
  let A := (C.bind id).last id
  let named := (((P.up id).up id).pair F A).congr
    (q := fun z => Checks.Pair mem (p z.1.1) z.1.2 z.2)
    fun _ => ⟨fun h => h.symm ▸ pair_valid _ _,pair_eq⟩
  let O' := (o.up id).up id
  let C' := (c.up id).up id
  let D' := (d.up id).up id
  let T' := (T.up id).up id
  let con := conflict O' C' D' ((R.up id).up id) F
  let bad := failure O' C' D' T' ((S.up id).up id) (fun z => δ z.1.1) ((x.up id).up id) F
  let cont := step O' D' T' ((W.up id).up id) F A
  exact Context.any (Context.any (named.code.and (con.or (bad.or cont))))

noncomputable def tree (o : C.Ref (fun _ => O)) (c : C.Ref (fun _ => M))
    (d : C.Ref (fun _ => K)) (T : C.Ref t) (S : C.Ref s)
    (δ : Γ → Mu) (x : C.Ref (fun γ => m (δ γ))) (R : C.Ref r) (W : C.Ref w) :
    C.Code (fun γ => Tree (Active (Source.serial (seq (t γ))))
      (Edge (Source.serial (seq (t γ))) (pattern (seq (t γ))))
      (Test.lowEdges (Data.entries (s γ)) (δ γ)) (Different (r γ)) (w γ)) := by
  let F := (C.last id).up id
  let A := (C.bind id).last id
  let init := empty ((o.up id).up id) ((d.up id).up id) F
  let start := Context.any (Context.any ((((W.up id).up id).link F A).and init).code)
  let rest := W.eachMem (move (o.up id) (c.up id) (d.up id) (T.up id) (S.up id)
    (fun z => δ z.1) (x.up id) (R.up id) (W.up id) (C.last id))
  exact start.and rest

noncomputable def omission (o : C.Ref (fun _ => O)) (c : C.Ref (fun _ => M))
    (d : C.Ref (fun _ => K)) (T : C.Ref t) (S : C.Ref s)
    (δ : Γ → Mu) (x : C.Ref (fun γ => m (δ γ))) :
    C.Code (fun γ => ∃ color : Kappa → Mu, ¬ MonoCopy (pattern (seq (t γ)))
      (Test.lowEdges (Data.entries (s γ)) (δ γ)) color) := by
  let F := C.last id
  let W := (C.bind id).last id
  let cert := tree ((o.up id).up id) ((c.up id).up id) ((d.up id).up id)
    ((T.up id).up id) ((S.up id).up id) (fun z => δ z.1.1) ((x.up id).up id) (F.up id) W
  let correct := total (c.up id) (d.up id) F
  apply (Context.any (correct.code.and (Context.any cert))).congr
  intro γ
  let u := seq (t γ)
  let low := Test.lowEdges (Data.entries (s γ)) (δ γ)
  let test := fun diff => ∃ W, Tree (Active (Source.serial u))
    (Edge (Source.serial u) (pattern u)) low diff W
  apply (colors (p := test)).trans
  obtain ⟨e⟩ := Certificate.enumeration u
  exact exists_congr fun _ => tree_iff e (Source.injective u)

end Continuum.Language.Block
