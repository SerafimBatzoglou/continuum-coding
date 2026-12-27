import OmegaAD.SetSize
import Moore.CommonDiamond

noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Model
open Continuum SmallName Value Logic Forcing bSet
variable {P : Type} [Preorder P] [Nonempty P] {p : P} {on : Bool}
    {x y : Obj P}

def almostDisjoint (Z : Obj P) : Value P :=
  (⨅ x, (x ∈ᴮ Z)ᶜ ⊔ Unbounded (trace x)) ⊓
    ⨅ x, ⨅ y, ((x ∈ᴮ Z) ⊓ (y ∈ᴮ Z) ⊓ (x =ᴮ y)ᶜ)ᶜ ⊔ Bounded (trace x) (trace y)

def allStationary (Z : Obj P) : Value P :=
  ⨅ x, (x ∈ᴮ Z)ᶜ ⊔ Moore.Common.stationarity (trace x)

theorem translate (h : (x ∈ᴮ familySet P on).atCond p) :
    (x =ᴮ write (trace x)).atCond p ∧ (members on (trace x)).atCond p := by
  rw [member] at h
  have u := unpack (subset h)
  exact ⟨u,congruent u h⟩

theorem apart (a : (x ∈ᴮ familySet P on).atCond p)
    (b : (y ∈ᴮ familySet P on).atCond p) (d : ((x =ᴮ y)ᶜ).atCond p) :
    ((Equal (trace x) (trace y))ᶜ).atCond p := by
  intro q k h
  exact d q k (eq_trans (eq_trans (Value.down _ k (translate a).1) (eq_write.mpr h))
    (eq_flip (Value.down _ k (translate b).1)))

theorem ad (h : AD (members (P := P) on) = ⊤) : almostDisjoint (familySet P on) = ⊤ := by
  apply Value.ext
  intro p
  have g : (AD (members (P := P) on)).atCond p := by rw [h]; trivial
  simp only [AD,inf_at,all_at,imp_at] at g
  simp only [almostDisjoint,inf_at,all_at,imp_at]
  refine iff_of_true ⟨fun _ q l u => g.1 _ q l (translate u).2,?_⟩ trivial
  exact fun _ _ q l u => g.2 _ _ q l
    ⟨⟨(translate u.1.1).2,(translate u.1.2).2⟩,apart u.1.1 u.1.2 u.2⟩

theorem stat (h : AllStat (members (P := P) true) = ⊤) :
    allStationary (familySet P true) = ⊤ := by
  apply Value.ext
  intro p
  have g : (AllStat (members (P := P) true)).atCond p := by rw [h]; trivial
  simp only [AllStat,all_at,imp_at,stat_at] at g
  refine iff_of_true ((all_at ..).mpr ?_) trivial
  intro x
  apply (imp_at ..).mpr
  intro q k u
  have b := g _ q k (translate u).2
  rw [Moore.Common.stationarity,Coordinates.existsRel_eq]
  intro r l t
  obtain ⟨s,w,c,y,z⟩ := (some_at ..).mp t r le_rfl
  exact z s le_rfl (b s (w.trans l) c ((FiniteHeight.Raised.club_iff _).mp y))

def Semantics (P : Type) [Preorder P] [Nonempty P] : Prop :=
  (∀ on, (∀ x : Obj P, (x ∈ᴮ familySet P on) = (formula on).truth (K P) x) ∧
    almostDisjoint (familySet P on) = ⊤ ∧
    Moore.Common.sameSize (familySet P on) (powers P) = ⊤) ∧
    allStationary (familySet P true) = ⊤

theorem semantics (h : Conclusions P) : Semantics P :=
  ⟨fun on => ⟨fun x => member x on,ad (h.1 on).1,set_size (h.1 on).2⟩,stat h.2⟩

end OmegaAD.Model
