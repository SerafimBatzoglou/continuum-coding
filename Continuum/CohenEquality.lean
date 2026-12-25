import Continuum.InternalPlateau
import Continuum.CohenObstruction

/-! # The terminal product obstruction with the actual equality as consequent -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName.Internal
open Cardinal Value bSet Fol Language FiniteHeight

variable {P : Type} [Preorder P] [Nonempty P] {p : P} {m : ℕ}

theorem continuum_upper (ccc : CCC P) (h : forcedAt p (powerEq 0 m)) :
    forcedAt p (atMost m) := by
  unfold forcedAt forced_in at *
  rw [powerEq_value ccc,le_cone,inf_at,base0] at h
  rw [atMost_eq ccc,le_cone,some_at]
  intro q l
  obtain ⟨r,k,f,e⟩ := (some_at ..).mp h.1 q l
  have eq (s : P) : (bv_powerset bSet.omega =ᴮ bv_powerset (ground P (ℵ₀).ord)).atCond s :=
    le_cone.mp (bv_powerset_congr (le_cone.mpr (omega_is_ground s)))
  have mem (s : P) (x : Obj P) (m : (x ∈ᴮ bv_powerset bSet.omega).atCond s) :=
    mem_subst (eq_refl x s) (eq s) m
  obtain ⟨u,v⟩ := (cover_iff ..).mp e
  exact ⟨r,k,f,(cover_iff ..).mpr ⟨fun x s d a => u x s d (mem s x a),
    fun x y i s d a b => v x y i s d (mem s x a) (mem s y b)⟩⟩

variable {U E I : Type} [Fintype U] [Fintype E] {φ : PiTwo U E}

theorem terminal_equality (large : base m ≤ #I) (p : Cohen.AddReals I)
    (pr : ZFC ⊢ₛ' (bd_imp (overH m φ) (powerEq 0 (m+1)) : sentence L_ZFC)) :
    ¬ forcedAt p (overH m φ) := by
  intro hit
  let J := I ⊕ Continuum.Index (base (m+2))
  let e : I ↪ J := ⟨Sum.inl,Sum.inl_injective⟩
  have big : base (m+1) < #J :=
    (strict (Nat.lt_succ_self (m+1))).trans_le ((mk_ord_toType _).symm.le.trans
      (mk_le_of_injective (show Function.Injective
        (Sum.inr : Continuum.Index (base (m+2)) → J) from Sum.inr_injective)))
  exact big.not_ge (many _ (continuum_upper (cohen_ccc J) (modus pr (cohen large e hit))))

end Continuum.SmallName.Internal
end
