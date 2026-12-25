module

public import Continuum.Arithmetic
public import Continuum.Instance

/-! # The full-domain presentations of ω + i -/

@[expose] public section
namespace Continuum.Language.Pattern
open Hereditary Cardinal Ordinal Addresses

noncomputable def numbers : Segment ℕ :=
  ⟨Codec.natural,O,fun _ => ⟨mem_O,by rintro ⟨n,rfl⟩; exact nat_mem _⟩⟩

noncomputable def seq (t : H) : Seq := by
  classical
  exact fun n => decide (mem (Hereditary.nat n) t)

theorem seq_iff (t : H) (n : ℕ) : seq t n = true ↔ mem (Hereditary.nat n) t := by
  simp [seq]

theorem seq_surj : Function.Surjective seq := by
  intro t
  obtain ⟨s,h⟩ := Codec.natural.view_onto {i | t i = true}
  refine ⟨s,funext fun n => Bool.eq_iff_iff.mpr ?_⟩
  rw [seq_iff]
  exact Set.ext_iff.mp h n

theorem short (i : Mu) : (ω + indexOrd i).card ≤ ℵ_ 2 := by
  rw [card_add,card_omega0]
  exact (add_le_add Packing.bk ((indexOrd_countable i).trans Packing.bk)).trans_eq
    (add_eq_self Packing.bk)

noncomputable def length (i : Mu) := Hereditary.ord _ (short i)

def Presented (o t a : H) : Prop :=
  ∃ f, Checks.Bij f o a ∧ ∀ x y : ℕ,
    mem (nat (Cantor.pair x y)) t ↔ Checks.ImageLt f a (nat x) (nat y)

theorem presented_iff (t : H) (i : Mu) : Presented O t (length i) ↔ Presents (seq t) i := by
  let B := Segment.standard _ (short i)
  have ok {e : ℕ ≃ (ω + indexOrd i).ToType} {f : H} (g : numbers.Graph B f e) (x y) :
      Checks.ImageLt f (length i) (nat x) (nat y) ↔ e x < e y :=
    (g.imageLt x y).trans (Segment.standard_mem _ _ _ _)
  constructor
  · rintro ⟨f,bj,h⟩
    obtain ⟨e,g⟩ := (numbers.bij_iff B f).mp bj
    exact ⟨e,fun x y => (seq_iff _ _).trans ((h x y).trans (ok g _ _))⟩
  · rintro ⟨e,h⟩
    obtain ⟨f,g⟩ := numbers.graph_exists B e
    exact ⟨f,(numbers.bij_iff B f).mpr ⟨e,g⟩,
      fun x y => (seq_iff _ _).symm.trans ((h x y).trans (ok g _ _).symm)⟩

variable {Γ : Type 1} {C : Context Γ} {s a : Γ → H}

noncomputable def check (o : C.Ref (fun _ => O)) (t : C.Ref s) (A : C.Ref a) :
    C.Code (fun γ => Presented O (s γ) (a γ)) := by
  let d := Codec.naturals (o.up id)
  let D := C.bind id
  let u := (D.last nat).up nat
  let v := (D.bind nat).last nat
  let f := C.last id
  let r := ((f.up nat).up nat).imageLt (((A.up id).up nat).up nat) u v
  let b := (u.term.pairNat v.term (((o.up id).up nat).up nat)).relation (((t.up id).up nat).up nat).term BRel.lt
  let pair := d.each ((d.up nat).each (b.iff r.both).yes)
  exact Context.any ((f.bij (o.up id) (A.up id)).code.and pair)

noncomputable def presentation (o : C.Ref (fun _ => O)) (t : C.Ref s)
    (i : Γ → Mu) (r : C.Ref (fun γ => m (i γ))) :
    C.Code (fun γ => Presents (seq (s γ)) (i γ)) := by
  let a := fun γ => length (i γ)
  let n : C.Term a :=
    Tagged.add (fun _ => ω) (fun γ => indexOrd (i γ))
      (s := fun _ => card_omega0.le.trans Packing.bk)
      (t := fun γ => (indexOrd_countable (i γ)).trans Packing.bk)
      (u := fun γ => short (i γ)) o.term r.term
  exact (n.use (check (o.keep a) (t.keep a) (C.known a))).congr
    fun γ => presented_iff _ _

end Continuum.Language.Pattern
