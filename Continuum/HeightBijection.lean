module

public import Continuum.HeightCodec

/-! # Positive certificates of bijections between represented sets -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language
variable {height : ℕ}

namespace Context
universe u
variable {Γ : Type u} {C : Context height Γ} {a : Γ → V height} {p : Γ × V height → Prop}

def Ref.ball (x : C.Ref a) (f : (C.bind id).Bounded p) :
    C.Bounded (fun γ => ∀ y, mem y (a γ) → p (γ,y)) := by
  refine ⟨.all x.slot f.formula,fun γ => ?_⟩
  rw [Matrix.eval_all,x.valid]
  exact forall_congr' fun y => imp_congr_right fun _ => f.correct (γ,y)

def Ref.bex (x : C.Ref a) (f : (C.bind id).Bounded p) :
    C.Bounded (fun γ => ∃ y, mem y (a γ) ∧ p (γ,y)) := by
  refine ⟨.ex x.slot f.formula,fun γ => ?_⟩
  rw [Matrix.eval_ex,x.valid]
  exact exists_congr fun y => and_congr_right fun _ => f.correct (γ,y)

def Bounded.iff {r q : Γ → Prop} (f : C.Bounded r) (g : C.Bounded q) :
    C.Bounded (fun γ => r γ ↔ q γ) :=
  ((f.imp g).and (g.imp f)).congr (fun _ => iff_iff_implies_and_implies.symm)

end Context

namespace Checks
open Language.Checks

def Bij (f A B : V height) : Prop :=
  (∀ x, mem x A → ∃ y, mem y B ∧ Link mem f x y) ∧
  (∀ y, mem y B → ∃ x, mem x A ∧ Link mem f x y) ∧
  (∀ x, mem x A → ∀ y, mem y B → ∀ z, mem z B → Link mem f x y → Link mem f x z → y = z) ∧
  (∀ y, mem y B → ∀ x, mem x A → ∀ z, mem z A → Link mem f x y → Link mem f z y → x = z)

end Checks

namespace Context
universe u
variable {Γ : Type u} {C : Context height Γ} {a b r : Γ → V height}

def Ref.bij (f : C.Ref r) (A : C.Ref a) (B : C.Ref b) :
    C.Bounded (fun γ => Checks.Bij (r γ) (a γ) (b γ)) := by
  let x := C.last id
  let y := (C.bind id).last id
  let z := ((C.bind id).bind id).last id
  let l := (f.up id).up id
  let m := l.up id
  let t := (x.up id).up id
  let w := y.up id
  let dom := A.ball ((B.up id).bex (l.link (x.up id) y))
  let ran := B.ball ((A.up id).bex (l.link y (x.up id)))
  let fun1 := A.ball ((B.up id).ball (((B.up id).up id).ball
    ((m.link t w).imp ((m.link t z).imp (w.eq z)))))
  let fun2 := B.ball ((A.up id).ball (((A.up id).up id).ball
    ((m.link w t).imp ((m.link z t).imp (w.eq z)))))
  exact dom.and (ran.and (fun1.and fun2))

end Context

structure Segment (height : ℕ) (X : Type) extends Codec height X where
  bound : V height
  member : ∀ y, mem y bound ↔ ∃ x, val x = y

namespace Segment
variable {X Y : Type} (A : Segment height X) (B : Segment height Y)

theorem inside (x : X) : mem (A.val x) A.bound := (A.member _).mpr ⟨_,rfl⟩

def Graph (f : V height) (e : X ≃ Y) : Prop :=
  ∀ x y, Checks.Link mem f (A.val x) (B.val y) ↔ e x = y

theorem graph_exists (e : X ≃ Y) : ∃ f, A.Graph B f e :=
  (A.toCodec.relation_onto B.toCodec (fun x y => e x = y)).imp fun _ h x y =>
    iff_of_eq (congrFun (congrFun h x) y)

theorem bij_iff (f : V height) : Checks.Bij f A.bound B.bound ↔ ∃ e, A.Graph B f e := by
  constructor
  · rintro ⟨dom,ran,one,two⟩
    have ex (x) : ∃ y, Checks.Link mem f (A.val x) (B.val y) := by
      obtain ⟨z,hz,l⟩ := dom _ (A.inside x)
      obtain ⟨y,rfl⟩ := (B.member _).mp hz
      exact ⟨y,l⟩
    choose g link using ex
    have eq (x y) (h : Checks.Link mem f (A.val x) (B.val y)) : g x = y :=
      B.inj (one _ (A.inside _) _ (B.inside _) _ (B.inside _) (link x) h)
    have inj : Function.Injective g := by
      intro x y e
      apply A.inj
      exact two _ (B.inside _) _ (A.inside x) _ (A.inside y) (link x) (by rw [e]; exact link y)
    have onto : Function.Surjective g := by
      intro y
      obtain ⟨z,hz,l⟩ := ran _ (B.inside y)
      obtain ⟨x,rfl⟩ := (A.member _).mp hz
      exact ⟨x,eq _ _ l⟩
    refine ⟨Equiv.ofBijective _ ⟨inj,onto⟩,fun x y => ⟨eq x y,?_⟩⟩
    change g x = y → _
    rintro rfl
    exact link _
  · rintro ⟨e,h⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨x,rfl⟩ := (A.member _).mp hz
      exact ⟨_,B.inside (e x),(h _ _).mpr rfl⟩
    · intro z hz
      obtain ⟨y,rfl⟩ := (B.member _).mp hz
      exact ⟨_,A.inside (e.symm y),(h _ _).mpr (e.apply_symm_apply y)⟩
    · intro a ha b hb c hc
      obtain ⟨x,rfl⟩ := (A.member _).mp ha
      obtain ⟨y,rfl⟩ := (B.member _).mp hb
      obtain ⟨z,rfl⟩ := (B.member _).mp hc
      rw [h,h]
      exact fun u v => congrArg _ (u.symm.trans v)
    · intro a ha b hb c hc
      obtain ⟨y,rfl⟩ := (B.member _).mp ha
      obtain ⟨x,rfl⟩ := (A.member _).mp hb
      obtain ⟨z,rfl⟩ := (A.member _).mp hc
      rw [h,h]
      exact fun u v => congrArg _ (e.injective (u.trans v.symm))

open Cardinal Ordinal
variable {ρ : Cardinal.{0}}

noncomputable def whole (h : ρ ≤ base height) : Segment height (Continuum.Index ρ) :=
  ⟨Codec.ordinal h,Codec.carrier h,Codec.member h⟩

noncomputable def initial (i : Continuum.Index ρ) (h : (Continuum.Index.rank i).card ≤ base height) :
    Segment height ↥(Set.Iio i) where
  val x := ord (Continuum.Index.rank x.val) ((Ordinal.card_le_card
    (Continuum.Index.rank_lt_rank.mpr (show x.val < i from x.property)).le).trans h)
  inj := by
    intro x y e
    exact Subtype.ext (Continuum.Index.rank_inj (toZFSet_injective (congrArg Subtype.val e)))
  small := (Continuum.Index.rank_card i).symm.le.trans h
  bound := ord (Continuum.Index.rank i) h
  member y := by
    constructor
    · intro hy
      obtain ⟨o,lt,rfl⟩ := member_ord hy
      let x := Continuum.Index.ofOrd o (lt.trans (Continuum.Index.rank_lt i))
      have below : x < i := Continuum.Index.rank_lt_rank.mp (by simpa [x] using lt)
      exact ⟨⟨x,below⟩,Subtype.ext (congrArg toZFSet (Continuum.Index.rank_ofOrd (lt.trans (Continuum.Index.rank_lt i))))⟩
    · rintro ⟨x,rfl⟩
      rw [mem_ord,Continuum.Index.rank_lt_rank]
      exact x.property

theorem initial_lt (i : Continuum.Index ρ) (h : (Continuum.Index.rank i).card ≤ base height) (x y : ↥(Set.Iio i)) :
    mem ((initial i h).val x) ((initial i h).val y) ↔ x < y := by
  simp only [initial,mem_ord,Continuum.Index.rank_lt_rank]
  rfl

end Segment
end Continuum.FiniteHeight
