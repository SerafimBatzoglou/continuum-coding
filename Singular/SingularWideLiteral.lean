import SingularWideCoords
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Zone
open Continuum SmallName Internal Language Value Cardinal Godel Ranks
open SingularProduct.Moving (Page Book signed mark signDense)
open BoolSet (name inj name_mem applied groundTest noConst compose compSlot)
open Language.Matrix (add add_none add_some)
open SmallName.Compiled (t_and t_mem t_neg)
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] {α : Type} {p q : P}
    {T : SingularProduct.Moving.Table κ} {Q : Read.Queries} {u : Zone κ}

open Read (validM applyM)
variable [Nonempty P]
theorem validValue (c : Catalogue u T Q) (k m a : α) (v : α → Obj P)
    (A : I κ → Value P) (ek : v k = domain κ P) (em : v m = name P (site κ))
    (ea : v a = write A) :
    truth (validM Q k m a) v = u.laws T A := by
  have sub : truth (Language.Matrix.subset a k) v = ⊤ := by
    apply top_unique
    intro p _
    rw [subAt _ _ _ ek,ea]
    exact subWrite _ _
  rw [validM,t_and,t_and,sub,top_inf_eq,t_and,allWrite _ _ _ ea,allDomain _ _ _ ek,
    allDomain _ _ _ ek]
  unfold laws
  congr 1
  · apply iInf_congr
    intro i
    simp only [applied,add_none,add_some,em,groundTest,(c.good _ (pt_in i))]
  congr 1
  · apply iInf_congr
    intro i
    rw [truth_imp,exWrite _ _ _ (show add v (name P (pt i)) (some a) = write A from ea)]
    simp only [applied,add_none,add_some,em,groundTest,c.need _ (pt_in i),
      c.answer _ (pt_in i) _ (pt_in _)]
  · apply iInf_congr
    intro i
    rw [allWrite _ _ _ (show add v (name P (pt i)) (some a) = write A from ea)]
    apply iInf_congr
    intro j
    rw [allWrite _ _ _ (show add (add v (name P (pt i))) (name P (pt j))
      (some (some a)) = write A from ea)]
    congr 1
    apply iInf_congr
    intro l
    simp only [t_and,truth_imp,t_neg,t_mem,applied,add_some,add_none,em,ea,write_mem,groundTest,
      c.reject _ _ (pt_in i) _ (pt_in j) _ (pt_in l)]


def record (u : Zone κ) (B : Book κ P) : Obj P := write (u.code B)
theorem recordPacked (u : Zone κ) (B : Book κ P) : Packed κ (u.record B) := by
  refine SmallName.Coordinates.packed_write u.big.le _ (mk_ord_toType κ).le ?_ _
  intro i
  apply BoolSet.packed u.big.le
  exact Height.down (Godel.smallOrd u.big.le (ZFSet.isOrdinal_toZFSet _)
    ((Ordinal.card_toZFSet _).trans (card_ord κ)).le) (pt_in i)

theorem literal (c : Catalogue u T Q) (B : Book κ P)
    (valid : ∀ p, B.Valid u.singular T p)
    (only : ∀ A : Book κ P, ∀ p, A.Valid u.singular T p → ∀ q ≤ p, A.SameAt B q)
    (k m a : α) (v : α → Obj P)
    (ek : v k = domain κ P) (em : v m = name P (site κ))
    (p : P) :
    (truth (validM Q k m a) v).atCond p ↔ (v a =ᴮ u.record B).atCond p := by
  let env (x : Obj P) := slots (domain κ P) (name P (site κ)) x x
  have aux (A : I κ → Value P) :
      truth (validM Q Slot.k Slot.b Slot.x) (env (write A)) = u.laws T A :=
    validValue c _ _ _ _ _ rfl rfl rfl
  have re : (validM Q Slot.k Slot.b Slot.x).rename (slots k m a a) = validM Q k m a := by
    simp only [validM,Language.Matrix.rename,Language.Matrix.subset,Language.Matrix.ex,
      Language.Matrix.imp,applyM,compose,compSlot,slots,Option.map_some,
      Option.map_none]
  rw [← re,truth_rename]
  have ev : v ∘ slots k m a a = env (v a) := by
    funext i
    cases i <;> simp [env,slots,ek,em]
  rw [ev]
  constructor
  · intro h
    have within : Within κ (v a) p :=
      (subAt Slot.x Slot.k (env (v a)) rfl p).mp
        (by rw [validM,t_and,t_and] at h; exact h.1.1)
    have eq := normalize _ within
    have h' : (truth (validM Q Slot.k Slot.b Slot.x)
        (env (write (trace κ (v a))))).atCond p := by
      apply truth_subst _ h
      intro i
      cases i
      · exact eq_refl _ _
      · exact eq_refl _ _
      · exact eq
      · exact eq
    rw [aux,lawAt] at h'
    exact eq_trans eq (writeExt (fun q l => u.reflect h'.1 l (only _ _ h'.2 q l)))
  · intro h
    have t : (truth (validM Q Slot.k Slot.b Slot.x) (env (u.record B))).atCond p := by
      rw [record,aux,lawAt,readCode]
      exact ⟨u.exactCode B p,valid p⟩
    apply truth_subst _ t
    intro i
    cases i
    · exact eq_refl _ _
    · exact eq_refl _ _
    · exact eq_flip h
    · exact eq_flip h

end Singular.Wide.Zone
end
