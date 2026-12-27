import SingularCondensation
namespace Singular.Godel
open Continuum Continuum.Language Cardinal Ordinal

theorem smallLevel (A x : V) (h : ClassOf A.val x.val) :
    ∃ b : Ords, (stage A.val b.val.val).card ≤ K ∧ x.val ∈ stage A.val b.val.val := by
  obtain ⟨w,p⟩ := (atSingular A x).mpr h
  obtain ⟨b,hb,M,hm,_,_,⟨o,_,_,_,_,t⟩,k⟩ :=
    (coversEval _ _ _ _).mp ((Matrix.absolute closed _ _).mp p)
  have e : M = stage A.val b := stageUnique t o
  have b' : Inside b := w.property.mem hb
  have m' : Inside M := w.property.mem hm
  exact ⟨⟨⟨b,b'⟩,(ordinal_iff _).mpr o⟩,
    show (stage A.val b).card ≤ K from e ▸ (show M.card ≤ K from m'.self),
    show x.val ∈ stage A.val b from e ▸ k⟩

theorem countImage (A : V) (f : Z → Z) (h : ∀ x : Subsets top, ∃ y : V, ClassOf A.val y.val ∧ f y.val = x.val.val) :
    2 ^ K ≤ Order.succ K := by
  choose y cl fy using h
  let D := {b : Ords // (stage A.val b.val.val).card ≤ K}
  let M (b : D) := stage A.val b.val.val.val
  have hits (x : Subsets top) : ∃ b : D, (y x).val ∈ M b := by
    obtain ⟨b,k,l⟩ := smallLevel A (y x) (cl x)
    exact ⟨⟨b,k⟩,l⟩
  choose b member using hits
  have em (a : D) : Nonempty (Height.Idx (M a) ↪ K.ord.ToType) :=
    (le_def _ _).mp (a.property.trans_eq (mk_ord_toType _).symm)
  let e (a : D) := Classical.choice (em a)
  let pos (a : D) (x : Subsets top) (m : (y x).val ∈ M a) :=
    e a ((Height.enum _).symm ⟨(y x).val,m⟩)
  let code (x : Subsets top) := (ordinalIndex (b x).val,pos (b x) x (member x))
  have inj : Function.Injective code := by
    intro x z same
    have eq : b x = b z := Subtype.ext (ordinalIndex.injective (congrArg Prod.fst same))
    have q : pos (b x) x (member x) = pos (b z) z (member z) := congrArg Prod.snd same
    have cancel (a c : D) (u : (y x).val ∈ M a) (v : (y z).val ∈ M c)
        (k : a = c) (l : pos a x u = pos c z v) : x = z := by
      subst c
      have eq := (Height.enum _).symm.injective ((e a).injective l)
      have hh := congrArg Subtype.val eq
      exact Subtype.ext (Subtype.ext ((fy x).symm.trans ((congrArg f hh).trans (fy z))))
    exact cancel _ _ _ _ eq q
  have cap := mk_le_of_injective ((subsets top).toEmbedding.trans
    (⟨code,inj⟩ : Subsets top ↪ Index × K.ord.ToType)).injective
  change top.val.powerset.card ≤ #(Index × K.ord.ToType) at cap
  rw [ZFSet.card_powerset,top_card,mk_prod,Cardinal.lift_id,Cardinal.lift_id,
    mk_ord_toType,mk_ord_toType] at cap
  exact cap.trans ((mul_le_mul' le_rfl (Order.le_succ K)).trans_eq
    (mul_eq_self ((aleph0_le_aleph _).trans (Order.le_succ K))))
theorem count (A : V) (h : ∀ x : Subsets top, ClassOf A.val x.val.val) :
    2 ^ K ≤ Order.succ K := countImage A id fun x => ⟨x.val,h x,rfl⟩
end Singular.Godel
