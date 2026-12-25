import Continuum.CardinalBarrier
import Continuum.OmegaTruth
import Continuum.Template

/-! # Finite cardinal lists and the escape clause in the Boolean model -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α : Type} {p q : P} {m : ℕ}

def inj (x k f : Obj P) := total x f k ⊓ functional x f k

theorem inj_subst {x y k j f : Obj P} (e : (x =ᴮ y).atCond p)
    (d : (k =ᴮ j).atCond p) (h : (inj x k f).atCond p) : (inj y j f).atCond p := by
  let a (u v : Obj P) : Option (Option Unit) → Obj P := add (add (fun _ => f) v) u
  have eq (u v : Obj P) : truth (Language.Matrix.inj none (some none) (some (some ())))
      (a u v) = inj u v f := truth_inj ..
  rw [← eq] at h ⊢
  apply truth_subst _ h
  rintro (_|(_|_))
  · exact e
  · exact d
  · exact eq_refl _ _

theorem inj_bound (inf : ℵ₀ ≤ κ) (ccc : CCC P) {a : Ordinal.{0}} {f : Obj P}
    (h : (inj (ground P a) (ground P κ.ord) f).atCond p) : a.card ≤ κ := by
  rw [← mk_toType]
  exact covered_bound inf (ccc.collects inf) ((cover_iff ..).mp h) (below P a)
    (fun i => mem_lt i.toOrd.property p)
    (fun _ _ _ _ e => Ordinal.ToType.mk.symm.injective (Subtype.ext (point_value e)))

theorem inj_witness (inf : ℵ₀ ≤ κ) {a : Ordinal.{0}} (small : a.card ≤ κ) (p : P) :
    ∃ f : Obj P, Packed κ f ∧ (inj (ground P a) (ground P κ.ord) f).atCond p := by
  have sz : #a.ToType ≤ κ := (mk_toType a).le.trans small
  obtain ⟨e⟩ : Nonempty (a.ToType ↪ Continuum.Index κ) :=
    (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  rw [ground_eq P a]
  refine ⟨_,?_,(cover_iff ..).mpr (explicit_cover (below P a) e p)⟩
  apply Packed.of_family inf _ sz
  intro i
  exact Packed.pair inf
    (Packed.ground_packed inf _ ((Ordinal.card_le_card i.toOrd.property.le).trans small))
    (Packed.ground_packed inf _ ((Ordinal.card_le_card (e i).toOrd.property.le).trans_eq
      (card_ord _)))

def lists (x k l : Obj P) :=
  ⨅ y : Obj P, y ∈ᴮ x ⟹ ⨆ f : Obj P, f ∈ᴮ l ⊓ inj y k f

theorem list_truth (v : α → Obj P) (x k l : α) :
    truth (Language.Matrix.listOf x k l) v = lists (v x) (v k) (v l) := by
  simp only [Language.Matrix.listOf,truth,truth_exists,truth_inj,
    Language.Matrix.add_some,Language.Matrix.add_none,lists,inj]

/-- All proper initial segments inject into κ, so the proposed ordinal
cannot exceed κ⁺. If it falls short, the escape graph fits in H(κ⁺). -/
theorem next_card (inf : ℵ₀ ≤ κ) (lev : FiniteLevels P) {x k l : Obj P}
    {μ : Cardinal.{0}} (cap : Collects μ P) (big : κ ≤ μ) (sz : Packed μ x)
    (prev : (k =ᴮ ground P κ.ord).atCond p)
    (ord : (ordinalValue x).atCond p) (ls : (lists x k l).atCond p)
    (no : ∀ f : Obj P, Packed μ f → ∀ q ≤ p, ¬ (inj x k f).atCond q) :
    (x =ᴮ ground P (Order.succ κ).ord).atCond p := by
  have cut := small_ord (inf.trans big) cap _ ((Internal.ordinal_iff ..).mp ord)
    (sz.in_domain (inf.trans big) cap le_rfl p)
  apply Value.regular
  intro q d
  obtain ⟨r,g,a,_,e⟩ := (mem_ground ..).mp cut q d
  have rp := g.trans d
  rcases lt_trichotomy a (Order.succ κ).ord with h|h|h
  · obtain ⟨f,s,u⟩ := inj_witness inf (Ordinal.card_le_iff.mpr h) r
    obtain ⟨I,b,w,t,z⟩ := s
    exact False.elim (no f ⟨I,b.trans big,w,t,z⟩ r rp
      (inj_subst (eq_flip e) (eq_flip (Value.down _ rp prev)) u))
  · exact ⟨r,g,h ▸ e⟩
  · have m := mem_subst (eq_refl _ _) (eq_flip e) (mem_lt h r)
    have a := (imp_at ..).mp ((all_at ..).mp ls _) r rp m
    obtain ⟨s,u,f,_,i⟩ := (some_at ..).mp a r le_rfl
    have b := inj_subst (eq_refl _ _) (Value.down _ (u.trans rp) prev) i
    exact False.elim (lev.barrier _ inf f _ ((cover_iff ..).mp b))

theorem every_truth (v : α → Obj P) (z : α) {n : ℕ} (F : Fin n → Language.Matrix α) :
    (truth (every z F) v).atCond p ↔ ∀ i, (truth (F i) v).atCond p := by
  induction n with
  | zero => rw [every,truth,bv_eq_refl]; exact iff_of_true trivial (fun i => i.elim0)
  | succ n ih =>
    rw [every,truth,inf_at,ih]
    exact ⟨fun ⟨h,g⟩ i => Fin.cases h g i,fun h => ⟨h 0,fun i => h i.succ⟩⟩

def escapeValue (a : Fin (m+1) → Obj P) (f : Obj P) :=
  ⨆ i : Fin m, inj (a i.succ) (a i.castSucc) f

theorem escape_truth (v : α → Obj P) (a : Fin (m+1) → α) (f : α) :
    truth (escape a f) v = escapeValue (v ∘ a) (v f) := by
  have e (F : Fin m → Language.Matrix α) :
      truth (every (a 0) F) v = ⨅ i, truth (F i) v :=
    Value.ext fun p => (every_truth ..).trans (all_at ..).symm
  simp only [escape,truth,e,truth_inj,compl_iInf,compl_compl,escapeValue,inj,
    Function.comp_apply]

def levels (P : Type) [Preorder P] [Nonempty P] (m : ℕ) (i : Fin (m+1)) :=
  ground P (base i.val).ord

theorem levels_small (i : Fin (m+1)) : Packed (base m) (levels P m i) :=
  Packed.ground_packed (aleph0_le_aleph _) _ ((card_ord _).le.trans
    (FiniteHeight.mono (Nat.le_of_lt_succ i.isLt)))

theorem normalize (lev : FiniteLevels P) (cap : Collects (base m) P) (v : α → Obj P) (a : Fin (m+1) → α) (l : Fin m → α)
    (sz : ∀ i, Packed (base m) (v (a i))) (ok : (truth (FiniteHeight.check a l) v).atCond p)
    (no : ∀ f : Candidates (base m) P, ∀ q ≤ p, ¬ (escapeValue (v ∘ a) f.val).atCond q) :
    ∀ i, (v (a i) =ᴮ levels P m i).atCond p := by
  rw [FiniteHeight.check,truth,inf_at,truth_omega _ _ (aleph0_le_aleph _) cap (sz 0),
    every_truth] at ok
  intro i
  induction i using Fin.induction with
  | zero =>
    simp only [levels,Fin.val_zero,base0,ord_aleph0]
    exact ok.1
  | succ i ih =>
    have g := ok.2 i
    rw [truth,truth_ordinal,truth,list_truth] at g
    unfold levels
    rw [Fin.val_succ,← FiniteHeight.succ]
    refine next_card (aleph0_le_aleph _) lev cap (FiniteHeight.mono (Nat.le_of_lt i.isLt))
      (sz i.succ) ih g.1 g.2.2 ?_
    intro f sf q d u
    exact no ⟨f,sf⟩ q d ((some_at ..).mpr fun r k => ⟨r,le_rfl,i,Value.down _ k u⟩)

theorem no_escape (ccc : CCC P) (m : ℕ) (f : Obj P) (p : P) :
    ¬ (escapeValue (levels P m) f).atCond p := by
  intro h
  obtain ⟨q,_,i,u⟩ := (some_at ..).mp h p le_rfl
  have b := inj_bound (aleph0_le_aleph _) ccc u
  rw [card_ord] at b
  exact (FiniteHeight.strict (Nat.lt_succ_self i.val)).not_ge b

end Continuum.FiniteHeight.Template.Boolean
end
