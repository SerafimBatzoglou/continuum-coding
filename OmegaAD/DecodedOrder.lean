import OmegaAD.Reading

/-! The raw order after evaluation, on the old alphabet with repetitions,
presents the repaired order with a formal top. -/
noncomputable section
namespace OmegaAD.CS.Reading
open Continuum Value Set OmegaAD.Tree OmegaAD.Spec
variable {X Y : Type} (d : Reading X Y)

def same (u v : Y) := d.start u = d.start v ∧ d.dim u = d.dim v ∧
  ∀ a, d.row u a = d.row v a

theorem readsSame (u v : Y) : Same (d.scroll u) (d.scroll v) () ↔ d.same u v := by
  constructor
  · intro h
    exact ⟨h.start,h.dim,fun a => h.agree a () le_rfl _ _ rfl rfl⟩
  · rintro ⟨a,b,c⟩
    apply same_iff.mpr
    rw [scroll,scroll,a,b,funext c]

def refines (x y : X) := d.ht y ≤ d.ht x ∧ (∀ a ≤ d.ht y, d.pay x a = d.pay y a) ∧
  ∀ u ∈ d.book y, ∃ v ∈ d.book x, d.same u v

theorem readsRefines (x y : X) :
    Refines (d.sheet x) (d.sheet y) () ↔ d.refines x y := by
  constructor
  · intro h
    refine ⟨h.ht,h.pay,fun u m => ?_⟩
    obtain ⟨⟨⟩,_,_,⟨v,t,rfl⟩,k⟩ := h.promises (d.scroll u) (mem_image_of_mem _ m) () le_rfl
    exact ⟨v,t,(d.readsSame _ _).mp k⟩
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,?_⟩
    rintro _ ⟨u,m,rfl⟩ ⟨⟩ _
    obtain ⟨v,t,k⟩ := c u m
    exact ⟨(),le_rfl,_,mem_image_of_mem d.scroll t,(d.readsSame _ _).mpr k⟩

def le (A : Value Unit) (R : Rel Unit) : Option X → Option X → Prop
  | _, none => True
  | none, some y => ¬(A.atCond () ∧ d.ready R y)
  | some x, some y => A.atCond () ∧ d.ready R y → A.atCond () ∧ d.ready R x ∧ d.refines x y

theorem readsOrder (A : Value Unit) (R : Rel Unit) (x y : Option X) :
    d.le A R x y ↔ ((system A R).le (x.map d.sheet) (y.map d.sheet)).atCond () := by
  cases y with
  | none =>
    rw [Option.map_none,compare_blank]
    exact Iff.rfl
  | some y =>
    cases x with
    | none =>
      rw [Option.map_none,Option.map_some,compare_missing]
      exact ⟨fun h _ _ k => h ⟨k.1,(d.readsReady _ _).mp (Truth.ready_at.mp k.2)⟩,
        fun h k => h () le_rfl ⟨k.1,Truth.ready_at.mpr ((d.readsReady _ _).mpr k.2)⟩⟩
    | some x =>
      rw [Option.map_some,Option.map_some,compare_present,imp_at]
      have un (B : Unit → Prop) : (∀ u, B u) ↔ B () := ⟨fun h => h (),fun h ⟨⟩ => h⟩
      simp only [un,inf_at,Truth.ready_at,Truth.refines_at,readsReady,readsRefines]
      exact ⟨fun h _ => h,fun h => h le_rfl⟩

theorem trivial_order {A : Value Unit} (off : ¬A.atCond ()) (R : Rel Unit) (x y : Option X) :
    d.le A R x y := (d.readsOrder ..).mpr (idle off _ _)

theorem quotient (h : d.Full) {A : Value Unit} (on : A.atCond ()) (U : Ground) :
    Presents U (Option X) (d.le A (U.name Unit)) none
      (fun x => interprets U (x.map d.sheet)) := by
  have eq : d.le A (U.name Unit) =
      fun x y => ((system A (U.name Unit)).le (x.map d.sheet) (y.map d.sheet)).atCond () :=
    funext fun x => funext fun y => propext (d.readsOrder ..)
  rw [eq]
  exact presents on U rfl (d.onto h)

end OmegaAD.CS.Reading
