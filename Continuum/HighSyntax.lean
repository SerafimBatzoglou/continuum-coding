module

public import Continuum.PresentationSyntax

/-! # Positive certificates that a real is not low at a given threshold -/

@[expose] public section
namespace Continuum.Language.High
open Hereditary Cardinal Ordinal Addresses

def Single (A B f : H) : Prop :=
  ∀ x, mem x A → ∀ y, mem y B → ∀ z, mem z B →
    Checks.Link mem f x y → Checks.Link mem f x z → y = z

theorem embedding_iff {X Y : Type} (A : Segment X) (B : Segment Y) (f : H) :
    Checks.Inj mem A.bound B.bound f ∧ Single A.bound B.bound f ↔
      ∃ e : X ↪ Y, ∀ x y, Checks.Link mem f (A.val x) (B.val y) ↔ e x = y := by
  constructor
  · rintro ⟨⟨dom,inj⟩,single⟩
    have ex (x) : ∃ y, Checks.Link mem f (A.val x) (B.val y) := by
      obtain ⟨z,hz,h⟩ := dom _ (A.inside x)
      obtain ⟨y,rfl⟩ := (B.member _).mp hz
      exact ⟨y,h⟩
    choose g hg using ex
    have i : Function.Injective g := by
      intro x y eq
      exact A.inj (inj _ (B.inside _) _ (A.inside _) _ (A.inside _) (hg x)
        (by rw [eq]; exact hg y))
    refine ⟨⟨g,i⟩,fun x y => ?_⟩
    change _ ↔ g x = y
    exact ⟨fun h => B.inj (single _ (A.inside _) _ (B.inside _) _ (B.inside _)
      (hg x) h),fun e => e ▸ hg x⟩
  · rintro ⟨e,h⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x hx
      obtain ⟨u,rfl⟩ := (A.member _).mp hx
      exact ⟨_,B.inside (e u),(h _ _).mpr rfl⟩
    · intro y hy x hx z hz
      obtain ⟨b,rfl⟩ := (B.member _).mp hy
      obtain ⟨a,rfl⟩ := (A.member _).mp hx
      obtain ⟨c,rfl⟩ := (A.member _).mp hz
      rw [h,h]
      exact fun p q => congrArg A.val (e.injective (p.trans q.symm))
    · intro x hx y hy z hz
      obtain ⟨a,rfl⟩ := (A.member _).mp hx
      obtain ⟨b,rfl⟩ := (B.member _).mp hy
      obtain ⟨c,rfl⟩ := (B.member _).mp hz
      rw [h,h]
      exact fun p q => congrArg B.val (p.symm.trans q)

def Rel (f i x y : H) : Prop :=
  ∃ u, mem u i ∧ ∃ v, mem v i ∧
    Checks.Link mem f u x ∧ Checks.Link mem f v y ∧ mem u v

def Coded (r i : H) : Prop :=
  ∃ f, (Checks.Inj mem i O f ∧ Single i O f) ∧
    (∀ a : ℕ, mem (nat (2*a)) r ↔ ∃ u, mem u i ∧ Checks.Link mem f u (nat a)) ∧
    ∀ a b : ℕ, mem (nat (2 * Cantor.pair a b + 1)) r ↔ Rel f i (nat a) (nat b)

noncomputable def seg (i : Mu) := Segment.standard _ ((indexOrd_countable i).trans Packing.bk)

theorem coded_iff (r : H) (i : Mu) :
    Coded r (m i) ↔ Test.Codes (Codec.natural.view r) i := by
  let A := seg i
  have entries (f : H) (e : Test.Domain i ↪ ℕ)
      (g : ∀ x y, Checks.Link mem f (A.val x) (nat y) ↔ e x = y) :
      (∀ a, (∃ u, mem u (m i) ∧ Checks.Link mem f u (nat a)) ↔ ∃ x, e x = a) ∧
      (∀ a b, Rel f (m i) (nat a) (nat b) ↔ ∃ x y, e x = a ∧ e y = b ∧ x < y) := by
    constructor
    · intro a
      constructor
      · rintro ⟨u,hu,l⟩
        obtain ⟨x,rfl⟩ := (A.member _).mp hu
        exact ⟨x,(g _ _).mp l⟩
      · rintro ⟨x,h⟩
        exact ⟨_,A.inside x,(g x _).mpr h⟩
    · intro a b
      constructor
      · rintro ⟨u,hu,v,hv,l,k,lt⟩
        obtain ⟨x,rfl⟩ := (A.member _).mp hu
        obtain ⟨y,rfl⟩ := (A.member _).mp hv
        exact ⟨x,y,(g _ _).mp l,(g _ _).mp k,(Segment.standard_mem _ _ _ _).mp lt⟩
      · rintro ⟨x,y,l,k,lt⟩
        exact ⟨_,A.inside x,_,A.inside y,(g _ _).mpr l,(g _ _).mpr k,
          (Segment.standard_mem _ _ _ _).mpr lt⟩
  constructor
  · rintro ⟨f,ok,u,v⟩
    obtain ⟨e,g⟩ := (embedding_iff A Pattern.numbers f).mp ok
    have p := entries f e g
    exact ⟨e,fun a => (u a).trans (p.1 a),fun a b => (v a b).trans (p.2 a b)⟩
  · rintro ⟨e,u,v⟩
    obtain ⟨f,h⟩ := A.toCodec.relation_onto Codec.natural (fun x y => e x = y)
    have g (x y) : Checks.Link mem f (A.val x) (nat y) ↔ e x = y :=
      iff_of_eq (congrFun (congrFun h x) y)
    have p := entries f e g
    exact ⟨f,(embedding_iff A Pattern.numbers _).mpr ⟨e,g⟩,
      fun a => (u a).trans (p.1 a).symm,fun a b => (v a b).trans (p.2 a b).symm⟩

variable {Γ : Type 1} {C : Context Γ} {a b r f x y : Γ → H}

def inject (A : C.Ref a) (B : C.Ref b) (F : C.Ref f) :
    C.Bounded (fun γ => Checks.Inj mem (a γ) (b γ) (f γ) ∧ Single (a γ) (b γ) (f γ)) := by
  let g := ((F.up id).up id).up id
  let x := ((C.last id).up id).up id
  let y := ((C.bind id).last id).up id
  let z := ((C.bind id).bind id).last id
  let s := A.ball ((B.up id).ball (((B.up id).up id).ball
    ((g.link x y).imp ((g.link x z).imp (y.eq z)))))
  let t : C.Bounded (fun γ => Checks.Inj mem (a γ) (b γ) (f γ)) :=
    ⟨.inj A.slot B.slot F.slot,fun γ => by simp [A.valid,B.valid,F.valid]⟩
  exact t.and s

def relation (I : C.Ref a) (F : C.Ref f) (X : C.Ref x) (Y : C.Ref y) :
    C.Bounded (fun γ => Rel (f γ) (a γ) (x γ) (y γ)) := by
  let u := (C.last id).up id
  let v := (C.bind id).last id
  let g := (F.up id).up id
  exact I.bex ((I.up id).bex ((g.link u ((X.up id).up id)).and
    ((g.link v ((Y.up id).up id)).and (u.inside v))))

noncomputable def domainBit (I : C.Ref a) (F : C.Ref f) (R : C.Ref r)
    (o : C.Ref (fun _ => O)) :
    C.Code (fun γ => ∀ j : ℕ, mem (nat (2*j)) (r γ) ↔
      ∃ u, mem u (a γ) ∧ Checks.Link mem (f γ) u (nat j)) := by
  let x := C.last nat
  let t := (Context.Term.numeral (C.bind nat) 2).times x.term
  let bit := t.relation (R.up nat).term BRel.lt
  let found := (I.up nat).bex (((F.up nat).up id).link
    ((C.bind nat).last id) (x.up id))
  exact (Codec.naturals o).each (bit.iff found.both).yes

noncomputable def orderBit (I : C.Ref a) (F : C.Ref f) (R : C.Ref r)
    (o : C.Ref (fun _ => O)) :
    C.Code (fun γ => ∀ j k : ℕ, mem (nat (2 * Cantor.pair j k + 1)) (r γ) ↔
      Rel (f γ) (a γ) (nat j) (nat k)) := by
  let D := (C.bind nat).bind nat
  let x := (C.last nat).up nat
  let y := (C.bind nat).last nat
  let t := ((Context.Term.numeral D 2).times (x.term.pairNat y.term ((o.up nat).up nat))).plus
    (Context.Term.numeral D 1)
  let bit := t.relation ((R.up nat).up nat).term BRel.lt
  let rel := relation ((I.up nat).up nat) ((F.up nat).up nat) x y
  exact Decode.each₂ (Codec.naturals o) (bit.iff rel.both).yes

noncomputable def code (i : Γ → Mu) (I : C.Ref (fun γ => m (i γ)))
    (R : C.Ref r) (o : C.Ref (fun _ => O)) :
    C.Code (fun γ => Test.Codes (Codec.natural.view (r γ)) (i γ)) := by
  let F := C.last id
  let j := I.up id
  let w := o.up id
  let t := R.up id
  let value := (inject j w F).code.and
    ((domainBit j F t w).and (orderBit j F t w))
  exact (Context.any value).congr fun γ => coded_iff (r γ) (i γ)

noncomputable def notLow (c : C.Ref (fun _ => M)) (o : C.Ref (fun _ => O))
    (R : C.Ref r) (δ : Γ → Mu) (d : C.Ref (fun γ => m (δ γ))) :
    C.Code (fun γ => ¬ Test.Low (Codec.natural.view (r γ)) (δ γ)) := by
  let D := Codec.domain Packing.mk_le c
  let i := C.last m
  let k := (i.inside (d.up m)).neg
  let z := code Prod.snd i (R.up m) (o.up m)
  apply (D.someOf (k.code.and z)).congr
  intro γ
  simp only [Test.Low,not_not,m,Codec.ordinal_mem,not_lt]

end Continuum.Language.High
