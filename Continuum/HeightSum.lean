module

public import Continuum.HeightTree

/-! # Ordinal addition by the order type of a tagged sum -/

@[expose] public section
namespace Continuum.FiniteHeight.Tagged
open Language Ordinal Cardinal
variable {height : ℕ}

variable {X Y : Type} (A : Segment height X) (B : Segment height Y)

noncomputable def tag : X ⊕ Y → V height
  | .inl x => pair (nat 0) (A.val x)
  | .inr y => pair (nat 1) (B.val y)

theorem tag_inj : Function.Injective (tag A B) := by
  rintro (x|y) (u|v) eq
  · exact congrArg Sum.inl (A.inj (pair_inj eq).2)
  · exact (Nat.zero_ne_one (nat_inj (pair_inj eq).1)).elim
  · exact (Nat.zero_ne_one (nat_inj (pair_inj eq).1).symm).elim
  · exact congrArg Sum.inr (B.inj (pair_inj eq).2)

noncomputable def sum : Segment height (X ⊕ Y) :=
  Segment.ofMap _ (tag_inj A B) (by
    rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add A.small B.small).trans_eq (add_eq_self (aleph0_le_aleph _)))

def TaggedBy (a b i j p : V height) : Prop :=
  (∃ u, mem u a ∧ p = pair i u) ∨ (∃ v, mem v b ∧ p = pair j v)

def SumTest (a b i j z : V height) : Prop :=
  (∀ p, mem p z → TaggedBy a b i j p) ∧
    (∀ u, mem u a → ∃ p, mem p z ∧ p = pair i u) ∧
    (∀ v, mem v b → ∃ p, mem p z ∧ p = pair j v)

theorem sum_mem (p : V height) :
    mem p (sum A B).bound ↔ TaggedBy A.bound B.bound (nat 0) (nat 1) p := by
  rw [Segment.member]
  constructor
  · rintro ⟨x|y,rfl⟩
    · exact Or.inl ⟨_,A.inside x,rfl⟩
    · exact Or.inr ⟨_,B.inside y,rfl⟩
  · rintro (⟨u,m,rfl⟩|⟨v,m,rfl⟩)
    · obtain ⟨x,rfl⟩ := (A.member _).mp m
      exact ⟨.inl x,rfl⟩
    · obtain ⟨y,rfl⟩ := (B.member _).mp m
      exact ⟨.inr y,rfl⟩

theorem sum_iff (z : V height) :
    SumTest A.bound B.bound (nat 0) (nat 1) z ↔ z = (sum A B).bound := by
  constructor
  · rintro ⟨sub,l,r⟩
    apply FiniteHeight.ext
    intro p
    rw [sum_mem]
    refine ⟨sub p,?_⟩
    rintro (⟨u,m,rfl⟩|⟨v,m,rfl⟩)
    · obtain ⟨_,ok,rfl⟩ := l u m
      exact ok
    · obtain ⟨_,ok,rfl⟩ := r v m
      exact ok
  · rintro rfl
    exact ⟨fun p => (sum_mem A B p).mp,
      fun u m => ⟨_,(sum_mem A B _).mpr (Or.inl ⟨u,m,rfl⟩),rfl⟩,
      fun v m => ⟨_,(sum_mem A B _).mpr (Or.inr ⟨v,m,rfl⟩),rfl⟩⟩

variable {Γ : Type 1} {C : Context height Γ} {a b i j z : Γ → V height}

def raw (l : C.Ref a) (r : C.Ref b) (x : C.Ref i) (y : C.Ref j) (s : C.Ref z) :
    C.Bounded (fun γ => SumTest (a γ) (b γ) (i γ) (j γ) (z γ)) := by
  let u := (C.last id).up id
  let v := (C.bind id).last id
  let t := (x.up id).up id
  let w := (y.up id).up id
  let sub := s.ball (((l.up id).bex (u.pair t v)).or ((r.up id).bex (u.pair w v)))
  let one := l.ball ((s.up id).bex (v.pair t u))
  let two := r.ball ((s.up id).bex (v.pair w u))
  exact sub.and (one.and two)

noncomputable def check (l : C.Ref a) (r : C.Ref b) (s : C.Ref z) :
    C.Code (fun γ => SumTest (a γ) (b γ) (nat 0) (nat 1) (z γ)) := by
  let u := fun _ : Γ => nat (height := height) 0
  let v := fun _ : Γ => nat (height := height) 1
  exact (Context.Term.numeral C 0).use ((Context.Term.numeral (C.given u) 1).use
    (raw ((l.keep u).keep v) ((r.keep u).keep v) ((C.known u).keep v)
      ((C.given u).known v) ((s.keep u).keep v)).code)

def order : BRel height := BRel.lt.lex BRel.lt

theorem comparison {o p : Ordinal.{0}} {s t}
    (x y : o.ToType ⊕ p.ToType) :
    (order (height := height)).rel (tag (Segment.standard o s) (Segment.standard p t) x)
      (tag (Segment.standard o s) (Segment.standard p t) y) ↔
    Sum.Lex (· < ·) (· < ·) x y := by
  have nn (i j : ℕ) : (BRel.lt (height := height)).rel (nat i) (nat j) ↔ i < j := by
    simp only [BRel.lt,nat,mem_ord,Nat.cast_lt]
  have mm (o : Ordinal.{0}) (h) (x y : o.ToType) :
      (BRel.lt (height := height)).rel ((Segment.standard o h).val x) ((Segment.standard o h).val y) ↔ x < y :=
    Segment.standard_mem _ _ _ _
  cases x <;> cases y <;>
    simp only [order,tag,BRel.lex_pair,nn,nat_inj.eq_iff,mm]
  · constructor
    · rintro (l|⟨_,h⟩)
      · exact (lt_irrefl _ l).elim
      · exact .inl h
    · intro h
      cases h with | inl l => exact Or.inr ⟨trivial,l⟩
  · exact iff_of_true (Or.inl Nat.zero_lt_one) (.sep _ _)
  · exact iff_of_false (by simp) (by intro h; cases h)
  · constructor
    · rintro (l|⟨_,h⟩)
      · exact (lt_irrefl _ l).elim
      · exact .inr h
    · intro h
      cases h with | inr l => exact Or.inr ⟨trivial,l⟩

noncomputable def add (o p : Γ → Ordinal.{0}) {s : ∀ γ, (o γ).card ≤ base height}
    {t : ∀ γ, (p γ).card ≤ base height} {u : ∀ γ, (o γ + p γ).card ≤ base height}
    (l : C.Term (fun γ => FiniteHeight.ord (o γ) (s γ)))
    (r : C.Term (fun γ => FiniteHeight.ord (p γ) (t γ))) :
    C.Term (fun γ => FiniteHeight.ord (o γ + p γ) (u γ)) := by
  let A := fun γ => Segment.standard (o γ) (s γ)
  let B := fun γ => Segment.standard (p γ) (t γ)
  let F := fun (x y z : V height) => SumTest x y (nat 0) (nat 1) z
  let T : C.Term (fun γ => (sum (A γ) (B γ)).bound) :=
    l.computeTwo r F check fun γ => sum_iff (A γ) (B γ)
  apply T.typeOf order
  intro γ
  apply order.typeOf_iff (sum (A γ) (B γ))
    (Sum.Lex (LT.lt : (o γ).ToType → _ → Prop) (LT.lt : (p γ).ToType → _ → Prop))
    (comparison (s := s γ) (t := t γ))
  rw [type_sum_lex]
  change typeLT (o γ).ToType + typeLT (p γ).ToType = _
  rw [type_toType,type_toType]

open Packing
noncomputable def shift {ρ η : Cardinal.{0}} (h : ρ ≤ base height) (k : η ≤ base (height+1))
    (inf : ℵ₀ ≤ ρ) (e : η = Order.succ ρ)
    (c : C.Ref (fun _ => Codec.carrier h))
    (i : Γ → Continuum.Index η) (t : C.Term (fun γ => Tuple.val k (i γ))) :
    C.Term (fun γ => (Columns.target h (Packing.shift inf e (i γ))).bound) := by
  let f := fun γ => Continuum.Index.rank (i γ)
  have small (γ) : (ρ.ord + f γ).card ≤ base height := by
    rw [card_add,card_ord]
    exact (add_le_add h (Tuple.sizeOfRank k _)).trans_eq (add_eq_self (aleph0_le_aleph _))
  apply (add (fun _ => ρ.ord) f (s := fun _ => (card_ord _).le.trans h)
    (t := fun γ => Tuple.sizeOfRank k (i γ)) (u := small) c.term t).congr
  intro γ
  exact Subtype.ext (congrArg toZFSet (shift_eq inf e (i γ)).symm)

end Continuum.FiniteHeight.Tagged
