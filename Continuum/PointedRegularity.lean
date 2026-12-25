import Continuum.PointedPack

/-! # Extensionality and regularity exclude both failure witnesses -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)
open Pointed (origin pairs)
open Template.Boolean (rowCert powerDomain topSet smallDomain)
variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}

variable {f : Obj P} {g h : Points m → Obj P} {i j : Points m}

variable {R : α → α → Value P} {u : α → Obj P}

theorem RealizesRelation.predecessors (t : RealizesRelation p R u) {i j : α}
    (h : ∀ k, Same p (edges u k i) (edges u k j)) : i = j := by
  have sub (i j : α) (e : ∀ k, Same p (edges u k i) (edges u k j))
      (x : Obj P) (q : P) (l : q ≤ p) (a : (x ∈ᴮ u i).atCond q) : (x ∈ᴮ u j).atCond q := by
    have m := t.tr _ _ _ l (family_entry u i q) a
    apply Value.regular
    intro r d
    obtain ⟨s,k,b,w⟩ := (family_mem ..).mp m r d
    exact ⟨s,k,mem_subst (eq_flip w) (eq_refl _ _) ((e b s (k.trans (d.trans l))).mp
      (mem_subst w (eq_refl _ _) (Value.down _ (k.trans d) a)))⟩
  exact t.inj i j p le_rfl ((Internal.eq_iff ..).mpr fun x q l =>
    ⟨sub i j h x q l,sub j i (fun k y b => (h k y b).symm) x q l⟩)

theorem no_descent (u : α → Obj P) (f : ℕ → α → Value P)
    (h : (downSequence (edges u) f).atCond p) : False := by
  let A : Obj P := .mk (ℕ × α) (fun w => u w.2) (fun w => f w.1 w.2)
  simp only [downSequence,inf_at,all_at,some_at,imp_at] at h
  obtain ⟨q,l,i,a⟩ := h.1 0 p le_rfl
  have mem : (u i ∈ᴮ A).atCond q := entry_mem A (0,i) a
  have reg := (le_cone.mp (regularity_aux (u i) (Γ := cone q)))
  simp only [all_at,imp,imp_at,some_at,inf_at] at reg
  obtain ⟨r,k,x,b,min⟩ := reg A q le_rfl mem q le_rfl
  obtain ⟨s,d,w,c,e⟩ := (raw_member ..).mp b r le_rfl
  change ℕ × α at w
  obtain ⟨t,j,v,g⟩ := h.1 (w.1+1) s (d.trans (k.trans l))
  have y : (u v ∈ᴮ A).atCond t := entry_mem A (w.1+1,v) g
  have m := h.2 w.1 w.2 v s (d.trans (k.trans l)) c t j g
  exact min _ t (j.trans d) y t le_rfl (mem_subst (eq_refl _ _) (eq_flip (Value.down _ j e)) m)

theorem RealizesRelation.no_defect (t : RealizesRelation p R u) :
    (defect R)ᶜ.atCond p := by
  intro q l a
  obtain ⟨r,k,h|h⟩ := (t.rel.mono l).bad a q le_rfl
  · simp only [extFailure,some_at,inf_at,all_at,Compiled.agree_at] at h
    obtain ⟨s,d,i,h⟩ := h r le_rfl
    obtain ⟨y,m,j,n,e⟩ := h s le_rfl
    exact n ((t.mono (m.trans (d.trans (k.trans l)))).predecessors e)
  · obtain ⟨s,_,f,h⟩ := (some_at ..).mp h r le_rfl
    exact no_descent u f h

end Continuum.FiniteHeight.Values
end
