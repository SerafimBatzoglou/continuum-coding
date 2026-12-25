import Continuum.AddressValues
import Continuum.BranchPreservation

/-! # Comparing two initial segments on a cone of conditions -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}

open Set StationaryName
open SmallName.Compiled (Maps from_source onto compare_images image_iff)
variable {ρ η : Cardinal.{0}} {A B F G x y z : Obj P}
    {i j k : Continuum.Index ρ} {b : Table.Address ρ}

omit [Nonempty P] in
theorem cut_le (p : P) (i j : Continuum.Index ρ)
    (R : P → Iio i → Iio j → Prop)
    (total : ∀ x, ∀ q ≤ p, ∃ r ≤ q, ∃ y, R r x y)
    (ord : ∀ {q r : P}, r ≤ q → q ≤ p → ∀ x y u v, R r x u → R q y v → x < y → u < v) :
    i ≤ j := by
  have lower (y : Iio i) : ∀ q ≤ p, ∀ v, R q y v → y.val ≤ v.val := by
    induction y using WellFoundedLT.induction with
    | ind y ih =>
      intro q l v h
      by_contra! bad
      let x : Iio i := ⟨v.val,bad.trans y.property⟩
      obtain ⟨r,k,u,g⟩ := total x q l
      exact (ih x bad r (k.trans l) u g).not_gt (ord k l x y u v g h bad)
  by_contra! h
  obtain ⟨r,k,u,g⟩ := total ⟨j,h⟩ p le_rfl
  exact (lower _ r k u g).not_gt u.property

omit [Nonempty P] in
theorem decision_bound (reg : RegularHeight ρ) (ccc : CCC P)
    (D : Continuum.Index ρ → P → Prop)
    (uniq : ∀ x y p q, D x p → D y q → Compatible p q → x = y) :
    ∃ b, ∀ x q, D x q → x < b := by
  let S := {x | ∃ p, D x p}
  let _ : Countable S := (ccc.countable_decisions D uniq).to_subtype
  obtain ⟨b,h⟩ := reg.strict_bound (mk_le_aleph0.trans_lt reg.unct) (fun i : S => i.val)
  exact ⟨b,fun x q hx => h ⟨x,q,hx⟩⟩

omit [Nonempty P] in
theorem agreement_club (reg : RegularHeight ρ) (ccc : CCC P)
    (D : Continuum.Index ρ → Continuum.Index ρ → P → Prop)
    (left : ∀ i x y p q, D x i p → D y i q → Compatible p q → x = y)
    (right : ∀ i x y p q, D i x p → D i y q → Compatible p q → x = y) :
    ∃ C : Set (Continuum.Index ρ), IsClub C ∧
      ∀ i ∈ C, ∀ x y p, D x y p → (x < i ↔ y < i) := by
  choose f hf using fun i => decision_bound reg ccc (fun x => D x i) (left i)
  choose g hg using fun i => decision_bound reg ccc (D i) (right i)
  refine ⟨_,IsClub.inter reg.cof_ne (reg.closed_points f) (reg.closed_points g),?_⟩
  exact fun i h x y p a => ⟨fun l => (hg x y p a).trans (h.2 x l),
    fun l => (hf y x p a).trans (h.1 y l)⟩

theorem point_in (i : Continuum.Index ρ) (p : P) :
    (pointAt P i ∈ᴮ ground P ρ.ord).atCond p := mem_lt i.toOrd.property p

theorem point_lt (i j : Continuum.Index ρ) (p : P) :
    (pointAt P i ∈ᴮ pointAt P j).atCond p ↔ i < j :=
  ⟨lt_of_mem,fun l => mem_lt l p⟩

theorem point_cut {a : Obj P} (h : (a ∈ᴮ pointAt P i).atCond p) :
    dense p fun q => ∃ x : Iio i, (a =ᴮ pointAt P x.val).atCond q := by
  rw [pointAt,below,mem_ground] at h
  intro q l
  obtain ⟨r,k,t,g,e⟩ := h q l
  let u := Ordinal.ToType.mk (o := ρ.ord) ⟨t,lt_trans g (show i.toOrd.val < ρ.ord from i.toOrd.property)⟩
  have a : u.toOrd.val = t := by simp only [u,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
  exact ⟨r,k,⟨u,show u.toOrd.val < i.toOrd.val from a.trans_lt g⟩,by
    change (_ =ᴮ ground P u.toOrd.val).atCond _
    rwa [a]⟩

theorem source_replace (u : Maps A B F x y p) (e : (x =ᴮ z).atCond p) :
    Maps A B F z y p :=
  ⟨mem_subst e (eq_refl _ _) u.src,u.tgt,mem_subst (pair_of_eq e (eq_refl _ _))
    (eq_refl _ _) u.hit⟩

theorem injective (h : (bij A B F).atCond p) (l : q ≤ p)
    (a : Maps A B F x z q) (b : Maps A B F y z q) : (x =ᴮ y).atCond q := by
  have u := h.2.2.2
  simp only [all_at,imp,imp_at] at u
  exact u z q l a.tgt x q le_rfl a.src y q le_rfl b.src q le_rfl a.hit q le_rfl b.hit

end Continuum.FiniteHeight.Values
end
