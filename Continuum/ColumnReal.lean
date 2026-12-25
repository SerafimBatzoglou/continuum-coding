module

public import Continuum.HighSyntax

/-! # The real read from the intersection of three column reals -/

@[expose] public section
namespace Continuum.Language
open Hereditary Cardinal Addresses

namespace Context.Domain
variable {Γ : Type 1} {C : Context Γ} {X : Type} {e : X → H} {p : Γ × X → Prop}

def every (d : C.Domain e) (f : (C.bind e).Both p) :
    C.Both (fun γ => ∀ x, p (γ,x)) :=
  ⟨d.each f.yes,(d.someOf f.no).congr fun _ => not_forall.symm⟩

def someOne (d : C.Domain e) (f : (C.bind e).Both p) :
    C.Both (fun γ => ∃ x, p (γ,x)) :=
  ⟨d.someOf f.yes,(d.each f.no).congr fun _ => not_exists.symm⟩

end Context.Domain

namespace Data

noncomputable def entries (s : H) (a : Kappa) : ColumnReal :=
  {z | Checks.Link mem s (k a) (pair (nat z.1) (nat z.2))}

theorem entries_surj : Function.Surjective entries := by
  intro x
  let a := Codec.ordinal (le_refl (ℵ_ 2))
  let b := Codec.natural.prod Codec.natural
  obtain ⟨s,e⟩ := a.relation_onto b (fun i z => z ∈ x i)
  exact ⟨s,funext fun i => Set.ext fun z => iff_of_eq (congrFun (congrFun e i) z)⟩

theorem read_iff (s : H) (a b c : Kappa) (i : ℕ) :
    i ∈ B (entries s a) (entries s b) (entries s c) ↔
      ∀ cut : ℕ, ∃ j, cut < j ∧ (i,j) ∈ entries s a ∧
        (i,j) ∈ entries s b ∧ (i,j) ∈ entries s c := by
  constructor
  · intro inf cut
    obtain ⟨j,hj,lt⟩ := Set.Infinite.exists_notMem_finite inf (Finset.range (cut+1)).finite_toSet
    exact ⟨j,by simpa using lt,hj⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro cut
    obtain ⟨j,lt,hj⟩ := h cut
    exact ⟨j,hj,lt⟩

variable {Γ : Type 1} {C : Context Γ} {s r : Γ → H} {u v w : Γ → Kappa}

noncomputable def simultaneous (o : C.Ref (fun _ => O)) (S : C.Ref s)
    (U : C.Ref (fun γ => k (u γ))) (V : C.Ref (fun γ => k (v γ)))
    (W : C.Ref (fun γ => k (w γ))) (i : Γ → ℕ) (I : C.Ref (fun γ => nat (i γ))) :
    C.Both (fun γ => i γ ∈ B (entries (s γ) (u γ)) (entries (s γ) (v γ))
      (entries (s γ) (w γ))) := by
  let d := Codec.naturals o
  let a := (C.last nat).up nat
  let j := (C.bind nat).last nat
  let z := ((I.up nat).up nat).term.pair j.term
  let m := (S.up nat).up nat
  let x := ((U.up nat).up nat).term.link z m
  let y := ((V.up nat).up nat).term.link z m
  let t := ((W.up nat).up nat).term.link z m
  let test := (a.term.natLt j.term).and (x.and (y.and t))
  exact (d.every ((d.up nat).someOne test)).congr
    fun γ => (read_iff (s γ) (u γ) (v γ) (w γ) (i γ)).symm

noncomputable def read (o : C.Ref (fun _ => O)) (S : C.Ref s)
    (u v w : Γ → Kappa)
    (U : C.Ref (fun γ => k (u γ))) (V : C.Ref (fun γ => k (v γ)))
    (W : C.Ref (fun γ => k (w γ))) (R : C.Ref r) :
    C.Code (fun γ => Codec.natural.view (r γ) =
      B (entries (s γ) (u γ)) (entries (s γ) (v γ)) (entries (s γ) (w γ))) := by
  let y := simultaneous (u := fun z => u z.1) (v := fun z => v z.1) (w := fun z => w z.1)
    (o.up nat) (S.up nat) (U.up nat) (V.up nat) (W.up nat) Prod.snd (C.last nat)
  let yes := ((C.last nat).inside (R.up nat)).both
  exact ((Codec.naturals o).each (yes.iff y).yes).congr fun _ => by rw [Set.ext_iff]; rfl

noncomputable def notLow (c : C.Ref (fun _ => M)) (o : C.Ref (fun _ => O))
    (S : C.Ref s) (δ : Γ → Mu) (d : C.Ref (fun γ => m (δ γ)))
    (u v w : Γ → Kappa)
    (U : C.Ref (fun γ => k (u γ))) (V : C.Ref (fun γ => k (v γ)))
    (W : C.Ref (fun γ => k (w γ))) :
    C.Code (fun γ => ¬ Test.lowEdges (entries (s γ)) (δ γ) (u γ) (v γ) (w γ)) := by
  let r := C.last id
  let check := read (o.up id) (S.up id) (fun z => u z.1) (fun z => v z.1)
    (fun z => w z.1) (U.up id) (V.up id) (W.up id) r
  let test := High.notLow (c.up id) (o.up id) r (fun z => δ z.1) (d.up id)
  apply (Context.any (check.and test)).congr
  intro γ
  unfold Test.lowEdges
  constructor
  · rintro ⟨r,e,h⟩
    exact e ▸ h
  · intro h
    obtain ⟨r,e⟩ := Codec.natural.view_onto
      (B (entries (s γ) (u γ)) (entries (s γ) (v γ)) (entries (s γ) (w γ)))
    exact ⟨r,e,e.symm ▸ h⟩

end Data
end Continuum.Language
