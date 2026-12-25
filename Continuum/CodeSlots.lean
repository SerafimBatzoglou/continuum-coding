import Continuum.PresentationValues

/-! # The injection and comparison slots of the real coding an ordinal -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}
namespace Compiled
open Hereditary BooleanTest.Game
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}
open BooleanTest BooleanTest.Eval Iteration.Final

variable {s f : Γ → H} (I : C.Ref a) (F : C.Ref f) (R : C.Ref s)
    (O' : C.Ref (fun _ => O)) (v : C.Slot → Obj P) (i : Mu)

theorem ordinal_rank {a : Ordinal.{0}} (j : a.ToType) :
    Ordinal.typein (LT.lt : a.ToType → _ → Prop) j = j.toOrd.val := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    let r := (LT.lt : a.ToType → _ → Prop)
    apply le_antisymm
    · by_contra! h
      obtain ⟨k,e⟩ := Ordinal.typein_surj r (h.trans (Ordinal.typein_lt_type r j))
      have l : k < j := (Ordinal.typein_lt_typein r).mp (e.trans_lt h)
      exact l.ne (Ordinal.ToType.mk.symm.injective (Subtype.ext ((ih k l).symm.trans e)))
    · by_contra! h
      let k : a.ToType := Ordinal.ToType.mk ⟨Ordinal.typein r j,h.trans j.toOrd.property⟩
      have e : k.toOrd.val = Ordinal.typein r j := by
        simp only [k,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
      have l : k < j := (Ordinal.ToType.mk.symm.lt_iff_lt).mp (show k.toOrd.val < j.toOrd.val from
        e.trans_lt h)
      exact l.ne (Ordinal.typein_injective r ((ih k l).trans e))

theorem mu_slot (P : Type) [Preorder P] [Nonempty P] (j : Mu) :
    below P _ j = ground P (indexOrd j) := by
  rw [indexOrd,ordinal_rank]; rfl

def codeGraph (f : Obj P) (i : Mu) : Test.Domain i → ℕ → Value P :=
  graph (Coordinates.ord P (indexOrd i)) (Coordinates.nat P) f

theorem initial (P : Type) [Preorder P] [Nonempty P] (j : Mu) :
    Enumeration (indexOrd j) (below P (indexOrd j)) :=
  ordinals P ((indexOrd_countable _).trans Packing.bk)

theorem injection_value (hi : v I.slot = ground P (indexOrd i))
    (ho : v O'.slot = ground P Ordinal.omega0) :
    truth (High.inject I O' F).formula v =
      (⨅ x, ⨆ a, codeGraph (v F.slot) i x a) ⊓ injection (codeGraph (v F.slot) i) := by
  simp only [High.inject,Context.Ref.ball,Context.Ref.link,Context.Ref.eq,Context.Ref.up,
    Context.last,Context.Bounded.and,Context.Bounded.imp,Language.Matrix.inj]
  simp (disch := simp only [Language.Matrix.add_some,hi,ho]) only [ball (initial P i),
    bex (naturals P),ball (naturals P),t_and,truth_link,truth_imp,t_eq,
    Language.Matrix.add_none,Language.Matrix.add_some,nat_eq,slot_eq]
  rw [← single_inverse,inf_assoc,
    inf_comm (singleGraph _)]
  rfl

omit [Nonempty P] in
theorem agree_reads (x y : Value P) : agree x y = reads x (lit y) :=
  Value.ext fun _ => (agree_at ..).trans (reads_iff ..).symm

theorem relation_value {x y : Γ → H} (X : C.Ref x) (Y : C.Ref y)
    (hi : v I.slot = ground P (indexOrd i)) {m n : ℕ}
    (hx : v X.slot = ground P m) (hy : v Y.slot = ground P n) :
    truth (High.relation I F X Y).formula v =
      ⨆ a, ⨆ b, codeGraph (v F.slot) i a m ⊓
        (codeGraph (v F.slot) i b n ⊓ Value.const P (a < b)) := by
  simp only [High.relation,Context.Ref.bex,Context.Ref.link,Context.Ref.inside,Context.Ref.up,
    Context.last,Context.Bounded.and]
  simp (disch := simp only [Language.Matrix.add_some,hi]) only [bex (initial P i),t_and,
    truth_link,t_mem,Language.Matrix.add_none,Language.Matrix.add_some,slot_mem,hx,hy]
  rfl

end Compiled

end Continuum.SmallName
end
