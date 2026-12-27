import OmegaAD.Specializes
import OmegaAD.Schedule

noncomputable section
namespace OmegaAD.Spec
open Continuum Forcing Cardinal Set Iteration.ListName OmegaAD.Tree
variable {T : Ground} {X Y : Type}

abbrev Sub (X : Type) := {s : Set X // #s ≤ ℵ₁}

theorem count (h : #X ≤ Forcing.Lambda) : #(Sub X) ≤ Forcing.Lambda :=
  Preparation.bounded FS.inf lambda_pow h

theorem functions (h : #X ≤ ℵ₁) (k : #Y ≤ Forcing.Lambda) :
    #(X → Y) ≤ Forcing.Lambda := by
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right k).trans
    ((power_le_power_left (aleph0_pos.trans_le FS.inf).ne' h).trans_eq lambda_pow)

theorem mu : #I ≤ Forcing.Lambda := (mk_ord_toType _).le.trans (cantor _).le

def sub {s : Set X} (h : s.Countable) : Sub X :=
  ⟨s,(mk_le_aleph0_iff.mpr h.to_subtype).trans aleph0_lt_aleph_one.le⟩

def name (Γ : Promise T) : I × ℕ × (I → Sub (Req ℕ)) :=
  (Γ.start,Γ.dim,fun a => sub (Γ.small a))

theorem name_inj : Function.Injective (name (T := T)) := by
  intro v w e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain ⟨c,d⟩ := Prod.mk.inj b
  have h : v.family = w.family := funext fun j => congrArg Subtype.val (congrFun d j)
  cases v
  cases w
  congr

theorem promise_size (T : Ground) : #(Promise T) ≤ Forcing.Lambda := by
  have h : #(Req ℕ) ≤ Forcing.Lambda := by
    rw [Req,mk_set]
    exact power_le_power_left two_ne_zero (mk_le_aleph0.trans aleph0_lt_aleph_one.le)
  exact (mk_le_of_injective name_inj).trans (prod FS.inf mu
    (prod FS.inf (mk_le_aleph0.trans FS.inf) (functions (mk_ord_toType _).le (count h))))

def code (p : Cond T) : I × (I → ℕ → ℚ) × Sub (Promise T) :=
  (p.ht,p.pay,sub p.count)

theorem code_inj : Function.Injective (code (T := T)) := by
  intro p q e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain ⟨c,d⟩ := Prod.mk.inj b
  have h : p.book = q.book := congrArg Subtype.val d
  exact le_antisymm (Cond.Ext.mk a.ge (fun j _ => congrFun c j) h.ge)
    (Cond.Ext.mk a.le (fun j _ => congrFun c.symm j) h.le)

theorem size (T : Ground) : #(Cond T) ≤ Forcing.Lambda :=
  (mk_le_of_injective code_inj).trans (prod FS.inf mu (prod FS.inf
    (functions (mk_ord_toType _).le (functions (mk_le_aleph0.trans aleph0_lt_aleph_one.le)
      (mk_le_aleph0.trans FS.inf))) (count (promise_size T))))

end OmegaAD.Spec
