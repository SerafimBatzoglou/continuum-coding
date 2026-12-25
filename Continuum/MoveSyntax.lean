module

public import Continuum.SourceSyntax

/-! # The local certificates in existential syntax. Positions and colors -/

@[expose] public section
namespace Continuum.Language
open Hereditary Cardinal Addresses

variable {Γ : Type 1} {C : Context Γ}

def Context.Ref.eachMem {s : Γ → H} {p : Γ × H → Prop} (S : C.Ref s)
    (f : (C.bind id).Code p) : C.Code (fun γ => ∀ y, mem y (s γ) → p (γ,y)) := by
  refine ⟨.all S.slot f.formula,fun γ => ?_⟩
  rw [Existential.holds_all,S.valid]
  exact forall_congr' fun y => imp_congr_right fun _ => f.correct (γ,y)

namespace Block

noncomputable def mu (c : C.Ref (fun _ => M)) : C.Domain m := Codec.domain Packing.mk_le c
noncomputable def kap (d : C.Ref (fun _ => K)) : C.Domain k := Codec.domain le_rfl d

def Total (f : H) : Prop :=
  ∀ a : Kappa, ∃ b : Mu, Checks.Link mem f (k a) (m b) ∧
    ∀ c : Mu, Checks.Link mem f (k a) (m c) → b = c

def Different (f : H) (a b : Kappa) : Prop :=
  ∃ i : Mu, Checks.Link mem f (k a) (m i) ∧ ¬ Checks.Link mem f (k b) (m i)

theorem colors {p : (Kappa → Kappa → Prop) → Prop} :
    (∃ f, Total f ∧ p (Different f)) ↔ ∃ h : Kappa → Mu, p (Diff h) := by
  have convert (f : H) (h : Kappa → Mu)
      (e : ∀ a b, Checks.Link mem f (k a) (m b) ↔ h a = b) :
      Different f = Diff h := by
    funext a b
    apply propext
    simp only [Different,e,Diff]
    exact ⟨fun ⟨i,eq,ne⟩ h => ne (h.symm.trans eq),fun ne => ⟨_,rfl,Ne.symm ne⟩⟩
  constructor
  · rintro ⟨f,total,hp⟩
    choose h e using total
    have rel (a b) : Checks.Link mem f (k a) (m b) ↔ h a = b :=
      ⟨(e a).2 b,fun t => t ▸ (e a).1⟩
    exact ⟨h,convert f h rel ▸ hp⟩
  · rintro ⟨h,hp⟩
    obtain ⟨f,e⟩ := (Codec.ordinal (le_refl (ℵ_ 2))).relation_onto
      (Codec.ordinal Packing.mk_le) (fun a b => h a = b)
    have rel (a b) : Checks.Link mem f (k a) (m b) ↔ h a = b :=
      iff_of_eq (congrFun (congrFun e a) b)
    exact ⟨f,fun a => ⟨_,(rel a _).mpr rfl,fun b => (rel a b).mp⟩,(convert f h rel).symm ▸ hp⟩

variable {f r g s : Γ → H} {i : Γ → ℕ} {u v : Γ → Kappa}

noncomputable def kEq (U : C.Ref (fun γ => k (u γ))) (V : C.Ref (fun γ => k (v γ))) :
    C.Bounded (fun γ => u γ = v γ) :=
  (U.eq V).congr fun _ => (Codec.ordinal (le_refl (ℵ_ 2))).inj.eq_iff

noncomputable def total (c : C.Ref (fun _ => M)) (d : C.Ref (fun _ => K)) (F : C.Ref f) :
    C.Bounded (fun γ => Total (f γ)) := by
  let a := (C.last k).up m
  let b := (C.bind k).last m
  let t := ((C.bind k).bind m).last m
  let W := (F.up k).up m
  let eq := ((b.up m).eq t).congr (q := fun z => z.1.2 = z.2)
    fun _ => (Codec.ordinal Packing.mk_le).inj.eq_iff
  let sing := (((mu c).up k).up m).all (((W.up m).link (a.up m) t).imp eq)
  exact (kap d).all (((mu c).up k).ex ((W.link a b).and sing))

noncomputable def different (c : C.Ref (fun _ => M)) (F : C.Ref f)
    (U : C.Ref (fun γ => k (u γ))) (V : C.Ref (fun γ => k (v γ))) :
    C.Bounded (fun γ => Different (f γ) (u γ) (v γ)) := by
  let I := C.last m
  exact (mu c).ex (((F.up m).link (U.up m) I).and (((F.up m).link (V.up m) I).neg))

noncomputable def empty (o : C.Ref (fun _ => O)) (d : C.Ref (fun _ => K))
    (F : C.Ref f) : C.Bounded (fun γ => Empty (f γ)) := by
  let j := (C.last nat).up k
  let b := (C.bind nat).last k
  exact (Codec.naturals o).all (((kap d).up nat).all ((((F.up nat).up k).link j b).neg))

noncomputable def nextCode (o : C.Ref (fun _ => O)) (d : C.Ref (fun _ => K))
    (F : C.Ref f) (I : C.Ref (fun γ => nat (i γ))) (U : C.Ref (fun γ => k (u γ)))
    (G : C.Ref g) : C.Bounded (fun γ => Next (f γ) (i γ) (u γ) (g γ)) := by
  let j := (C.last nat).up k
  let b := (C.bind nat).last k
  let old := ((F.up nat).up k).link j b
  let eq := (j.eq ((I.up nat).up k)).congr (q := fun z => z.1.2 = i z.1.1)
    fun _ => nat_inj.eq_iff
  let same := kEq (u := Prod.snd) (v := fun z => u z.1.1) b ((U.up nat).up k)
  let test := (((G.up nat).up k).link j b).imp (old.or (eq.and same))
  exact (Codec.naturals o).all (((kap d).up nat).all test)


noncomputable def conflict (o : C.Ref (fun _ => O)) (c : C.Ref (fun _ => M))
    (d : C.Ref (fun _ => K)) (R : C.Ref r) (F : C.Ref f) :
    C.Code (fun γ => Conflict (Different (r γ)) (f γ)) := by
  let N := Codec.naturals o
  let D := (C.bind nat).bind nat
  let i := (((C.last nat).up nat).up k).up k
  let j := (((C.bind nat).last nat).up k).up k
  let a := (D.last k).up k
  let b := (D.bind k).last k
  let W := (((F.up nat).up nat).up k).up k
  let A := (((R.up nat).up nat).up k).up k
  let B := (((c.up nat).up nat).up k).up k
  let ne := (i.eq j).neg.congr (q := fun z => z.1.1.1.2 ≠ z.1.1.2)
    fun _ => not_congr nat_inj.eq_iff
  let bad := ne.and (kEq (u := fun z => z.1.2) (v := Prod.snd) a b)
  let dif := different (u := fun z => z.1.2) (v := Prod.snd) B A a b
  let test := (W.link i a).and ((W.link j b).and (bad.or dif))
  let Z := ((kap d).up nat).up nat
  exact (N.ex ((N.up nat).ex (Z.ex ((Z.up k).ex test)))).code

noncomputable def failure {t : Γ → H} (o : C.Ref (fun _ => O)) (c : C.Ref (fun _ => M))
    (d : C.Ref (fun _ => K)) (T : C.Ref t) (S : C.Ref s)
    (δ : Γ → Mu) (x : C.Ref (fun γ => m (δ γ))) (F : C.Ref f) :
    C.Code (fun γ => Failure (Edge (Source.serial (Pattern.seq (t γ))) (pattern (Pattern.seq (t γ))))
      (Test.lowEdges (Data.entries (s γ)) (δ γ)) (f γ)) := by
  let N := Codec.naturals o
  let D := ((C.bind nat).bind nat).bind nat
  let i := ((C.last nat).up nat).up nat
  let j := ((C.bind nat).last nat).up nat
  let l := ((C.bind nat).bind nat).last nat
  let O' := ((o.up nat).up nat).up nat
  let e := Source.edge (i := fun z => z.1.1.2) (j := fun z => z.1.2) (l := Prod.snd)
    O' (((T.up nat).up nat).up nat) i.term j.term l.term
  let a := ((D.last k).up k).up k
  let b := ((D.bind k).last k).up k
  let y := ((D.bind k).bind k).last k
  let W := (((((F.up nat).up nat).up nat).up k).up k).up k
  let no := Data.notLow ((((((c.up nat).up nat).up nat).up k).up k).up k)
    (((O'.up k).up k).up k) ((((((S.up nat).up nat).up nat).up k).up k).up k)
    (fun z => δ z.1.1.1.1.1.1) ((((((x.up nat).up nat).up nat).up k).up k).up k)
    (fun z => z.1.1.2) (fun z => z.1.2) Prod.snd a b y
  let u := W.link (((i.up k).up k).up k) a
  let v := W.link (((j.up k).up k).up k) b
  let w := W.link (((l.up k).up k).up k) y
  let test := u.code.and (v.code.and (w.code.and ((((e.up k).up k).up k).and no)))
  let Z := (((kap d).up nat).up nat).up nat
  let sub := Z.someOf ((Z.up k).someOf (((Z.up k).up k).someOf test))
  exact N.someOf ((N.up nat).someOf (((N.up nat).up nat).someOf sub))

end Block
end Continuum.Language
