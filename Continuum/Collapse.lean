module

public import Continuum.PowerOrder

/-! # Pointed well-founded extensional relations on K -/

@[expose] public section
namespace Continuum.FiniteHeight.Pointed
open Cardinal

variable {m : ℕ} {R : Points m → Points m → Prop}

def Extensional (R : Points m → Points m → Prop) :=
  ∀ i j, (∀ k, R k i ↔ R k j) → i = j

def Collapse (R : Points m → Points m → Prop) (f : Points m → V m) :=
  ∀ i y, mem y (f i) ↔ ∃ j, R j i ∧ f j = y

theorem collapse_exists (wf : WellFounded R) : ∃ f, Collapse R f := by
  have step (i : Points m) (f : ∀ j, R j i → V m) :
      ∃ a, ∀ x, mem x a ↔ ∃ j, ∃ h : R j i, f j h = x := by
    obtain ⟨a,g⟩ := collect (fun j : {k // R k i} => f j.val j.property)
      ((mk_subtype_le _).trans (mk_ord_toType _).le)
    exact ⟨a,fun x => (g x).trans Subtype.exists⟩
  choose op h using step
  refine ⟨wf.fix (C := fun _ => V m) op,?_⟩
  intro i y
  rw [WellFounded.fix_eq wf op i,h]
  simp only [exists_prop]

variable {f g : Points m → V m}

theorem Collapse.wellFounded (h : Collapse R f) : WellFounded R := by
  have wf := InvImage.wf (fun i => (f i).val) ZFSet.mem_wf
  exact wf.mono (fun i j hij => (h j (f i)).mpr ⟨i,hij,rfl⟩)

theorem Collapse.unique (hf : Collapse R f) (hg : Collapse R g) : f = g := by
  funext i
  induction i using hf.wellFounded.induction with
  | h i ih =>
    apply ext
    intro y
    rw [hf,hg]
    exact exists_congr fun j => and_congr_right fun h => by rw [ih j h]

theorem Collapse.inj (hf : Collapse R f) (e : Extensional R) : Function.Injective f := by
  intro i
  induction i using hf.wellFounded.induction with
  | h i ih =>
    intro j eq
    apply e
    intro k
    constructor
    · intro ki
      have link := (hf i _).mpr ⟨k,ki,rfl⟩
      rw [eq,hf] at link
      obtain ⟨l,lj,el⟩ := link
      exact (ih k ki el.symm).symm ▸ lj
    · intro kj
      have link := (hf j _).mpr ⟨k,kj,rfl⟩
      rw [← eq,hf] at link
      obtain ⟨l,li,el⟩ := link
      exact ih l li el ▸ li

theorem Collapse.extensional (hf : Collapse R f) (inj : Function.Injective f) : Extensional R := by
  intro i j e
  apply inj
  apply ext
  intro y
  rw [hf,hf]
  exact exists_congr fun k => and_congr (e k) Iff.rfl

theorem Collapse.transitive (hf : Collapse R f) :
    ∃ z : V m, z.val.IsTransitive ∧ ∀ y, mem y z ↔ ∃ i, f i = y := by
  obtain ⟨z,hz⟩ := collect f (mk_ord_toType _).le
  refine ⟨z,?_,hz⟩
  intro x hx y hy
  let a : V m := ⟨x,z.property.mem hx⟩
  let b : V m := ⟨y,a.property.mem hy⟩
  obtain ⟨i,e⟩ := (hz a).mp hx
  obtain ⟨j,_,eq⟩ := (hf i b).mp (by rw [e]; exact hy)
  exact (hz b).mpr ⟨j,eq⟩

theorem present (x : V m) (o : Points m) :
    ∃ (R : Points m → Points m → Prop) (f : Points m → V m),
      Collapse R f ∧ Function.Injective f ∧ f o = x := by
  classical
  obtain ⟨z,t,hz,hx⟩ := Height.cover (aleph0_le_aleph _) _ x.property
  let y := (top m).val ∪ z
  have trans : y.IsTransitive := (ZFSet.isOrdinal_toZFSet _).isTransitive.union t
  have size : y.card = base m := by
    refine le_antisymm (ZFSet.card_union_le.trans ?_) ?_
    · exact (add_le_add (top_card m).le (Order.lt_succ_iff.mp hz)).trans_eq
        (Cardinal.add_eq_self (aleph0_le_aleph _))
    · exact (top_card m).symm.le.trans (ZFSet.card_mono (fun _ h => ZFSet.mem_union.mpr (.inl h)))
  let Y : V m := ⟨y,Height.inside trans size.le _ (fun _ h => h)⟩
  obtain ⟨a⟩ : Nonempty (Points m ≃ Idx Y) :=
    Cardinal.eq.mp ((mk_ord_toType _).trans size.symm)
  let e := a.trans (index Y)
  let b : El Y := ⟨x,ZFSet.mem_union.mpr (.inr hx)⟩
  let g := (Equiv.swap o (e.symm b)).trans e
  let f := fun i => (g i).val
  refine ⟨fun j i => mem (f j) (f i),f,?_,fun _ _ h => g.injective (Subtype.ext h),?_⟩
  · intro i w
    constructor
    · intro h
      obtain ⟨j,hj⟩ := g.surjective ⟨w,trans _ (g i).property h⟩
      have eq : f j = w := congrArg Subtype.val hj
      exact ⟨j,show mem (f j) (f i) by rw [eq]; exact h,eq⟩
    · rintro ⟨j,h,rfl⟩
      exact h
  · exact congrArg Subtype.val (show g o = b by simp [g])

end Continuum.FiniteHeight.Pointed
