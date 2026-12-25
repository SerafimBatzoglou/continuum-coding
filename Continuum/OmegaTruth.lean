import Continuum.DomainTruth
import Continuum.OrdinalClass

/-! # Identifying ω in the membership test on arbitrary small names -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}

theorem truth_ordinal (v : α → Obj P) (a : α) :
    truth (Language.Matrix.ordinal a) v = ordinalValue (v a) := by
  rw [Language.Matrix.ordinal,truth,truth_trans,truth]
  simp only [truth_trans,Language.Matrix.add_none,ordinalValue]

def limitValue (x : Obj P) : Value P :=
  (⨆ y : Obj P, y ∈ᴮ x) ⊓ ⨅ y : Obj P, y ∈ᴮ x ⟹ ⨆ z : Obj P, z ∈ᴮ x ⊓ y ∈ᴮ z

theorem truth_limit (v : α → Obj P) (a : α) :
    truth (Language.Matrix.limit a) v = limitValue (v a) := by
  simp only [Language.Matrix.limit,truth,truth_exists,Language.Matrix.add_none,
    Language.Matrix.add_some,bv_eq_refl,inf_top_eq,limitValue]

theorem limit_subst {x y : Obj P} (e : (x =ᴮ y).atCond p)
    (h : (limitValue x).atCond p) : (limitValue y).atCond p := by
  rw [← show truth (Language.Matrix.limit ()) (fun _ => x) = _ from truth_limit ..] at h
  rw [← show truth (Language.Matrix.limit ()) (fun _ => y) = _ from truth_limit ..]
  exact truth_subst _ h (fun _ => e)

theorem finite_not_limit {a : Ordinal.{0}} (lt : a < Ordinal.omega0) (p : P) :
    ¬ (limitValue (ground P a)).atCond p := by
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp lt
  intro h
  cases n with
  | zero =>
    obtain ⟨r,_,x,m⟩ := (some_at ..).mp h.1 p le_rfl
    obtain ⟨_,_,b,l,_⟩ := (mem_ground ..).mp m r le_rfl
    exact (not_lt_of_ge (by simp : ((0 : ℕ) : Ordinal) ≤ b)) l
  | succ n =>
    have lt : (n : Ordinal.{0}) < ↑(n+1) := Nat.cast_lt.mpr (Nat.lt_succ_self n)
    have val := (imp_at ..).mp ((all_at ..).mp h.2 (ground P n)) p le_rfl (mem_lt lt p)
    obtain ⟨r,_,z,m,b⟩ := (some_at ..).mp val p le_rfl
    obtain ⟨s,l,u,k,e⟩ := (mem_ground ..).mp m r le_rfl
    have ne := lt_of_mem (mem_subst (eq_refl _ _) e (Value.down _ l b))
    rw [Nat.cast_succ,← Order.succ_eq_add_one,Order.lt_succ_iff] at k
    exact ne.not_ge k

theorem omega_limit (p : P) : (limitValue (ground P Ordinal.omega0)).atCond p := by
  rw [limitValue,inf_at,some_at,all_at]
  refine ⟨fun q _ => ⟨q,le_rfl,_,mem_lt (Ordinal.natCast_lt_omega0 0) q⟩,?_⟩
  intro x
  apply (imp_at ..).mpr
  intro q _ m
  rw [some_at]
  intro r k
  obtain ⟨s,d,b,l,e⟩ := (mem_ground ..).mp m r k
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp l
  exact ⟨s,d,_,mem_lt (Ordinal.natCast_lt_omega0 (n+1)) s,mem_subst (eq_flip e)
    (eq_refl _ _) (mem_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n)) s)⟩

theorem truth_omega (v : α → Obj P) (a : α) (inf : ℵ₀ ≤ κ) (cap : Collects κ P)
    (m : Packed κ (v a)) :
    truth (Language.Matrix.omega a) v = v a =ᴮ ground P Ordinal.omega0 := by
  rw [Language.Matrix.omega,truth,truth_ordinal,truth,truth_limit,truth]
  simp only [truth,truth_limit,Language.Matrix.add_none]
  apply Value.ext
  intro p
  constructor
  · rintro ⟨o,u,b⟩
    have small := small_ord inf cap _ ((ordinal_iff ..).mp o) (m.in_domain inf cap le_rfl p)
    apply Value.regular
    intro q l
    obtain ⟨s,d,t,_,e⟩ := (mem_ground ..).mp small q l
    rcases lt_trichotomy t Ordinal.omega0 with lt|eq|gt
    · exact False.elim (finite_not_limit lt s (limit_subst e (Value.down _ (d.trans l) u)))
    · exact ⟨s,d,eq ▸ e⟩
    · have inside := mem_subst (eq_refl _ _) (eq_flip e) (mem_lt gt s)
      exact False.elim ((imp_at ..).mp ((all_at ..).mp b _) s (d.trans l) inside s le_rfl
        (omega_limit s))
  · intro e
    refine ⟨(ordinal_iff ..).mpr (ord_eq_subst (eq_flip e) (ground_ord _ _)),
      limit_subst (eq_flip e) (omega_limit _),?_⟩
    apply (all_at ..).mpr
    intro x
    apply (imp_at ..).mpr
    intro q l h r k a
    have mem := mem_subst (eq_refl _ _) (Value.down _ l e) h
    obtain ⟨s,d,t,lt,u⟩ := (mem_ground ..).mp mem r k
    exact finite_not_limit lt s (limit_subst u (Value.down _ d a))

end Continuum.SmallName
end
