import SingularBuildAbsolute
/-! Bounded stage certificates have a unique Boolean value at ground ordinal
arguments. There is no groundness assumption on the certificate itself. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

theorem traceExact (d a f b m : α) (v : α → Obj P)
    (e : v a = name P A) (s : v b = name P B) (o : B.IsOrdinal)
    (h : (truth (traceM d a f b m) v).atCond p) :
    (v m =ᴮ name P (stage A B)).atCond p := by
  simp only [traceM,t_and,inf_at,t_mem] at h
  obtain ⟨house',hn,total,prev,last⟩ := h
  have H : ∀ q ≤ p, Room (v d) q := fun q l => house d v (Value.down _ l house')
  have enter (j : Z) (m : j ∈ B) (q : P) : (name P j ∈ᴮ v b).atCond q := by
    rw [s]; exact inside m q
  have t : Total (v d) (v f) B p := by
    intro j m q l
    obtain ⟨r,k,y,n,g⟩ := exAt _ _ _ (allAt _ _ _ (Value.down _ l total) (enter _ m q))
    rw [truth_link] at g
    exact ⟨r,k,y,n,g⟩
  apply buildExact d a f b m v e s H hn t _ last
  intro j
  induction j using ZFSet.inductionOn with
  | _ j ih =>
    intro m' q l y n g
    have r := allAt _ _ _ (Value.down _ l prev) (enter _ m' q)
    have r' := allAt _ _ _ r (u := y) (by exact n)
    rw [truth_imp,truth_link,imp_at] at r'
    let v' := add (add v (name P j)) y
    let lift := fun t : α => some (some t)
    refine buildExact (lift d) (lift a) (lift f) (some none) none v' e rfl
      (fun r k => H r (k.trans l)) n ?_ ?_ (r' q le_rfl g)
    · exact fun i k u b' => t i (o.mem_trans k m') u (b'.trans l)
    · exact fun i k u b' => ih i k (o.mem_trans k m') u (b'.trans l)

theorem checkExact (a b m w : α) (v : α → Obj P)
    (e : v a = name P A) (s : v b = name P B) (o : B.IsOrdinal)
    (h : (truth (checkM a b m w) v).atCond p) :
    (v m =ᴮ name P (stage A B)).atCond p := by
  rw [checkM,t_and,inf_at] at h
  apply Value.regular
  intro q l
  obtain ⟨r,k,U,_,t⟩ := exAt _ _ _ (Value.down _ l h.2)
  obtain ⟨u,j,F,_,d⟩ := exAt _ _ _ t
  let lift := fun t : α => some (some t)
  exact ⟨u,j.trans k,traceExact (some none) (lift a) none (lift b) (lift m)
    (add (add v U) F) e s o d⟩

theorem emptyExact (a : α) (v : α → Obj P) (h : (truth (Code.empty a) v).atCond p) :
    (v a =ᴮ name P ∅).atCond p := by
  apply (Internal.eq_iff ..).mpr
  intro x q l
  constructor
  · intro n
    have t := allAt _ _ _ (Value.down _ l h) n
    rw [t_neg,t_eq] at t
    exact (t q le_rfl (eq_refl _ _)).elim
  · intro n
    obtain ⟨_,_,z,m,_⟩ := (name_mem ..).mp n q le_rfl
    exact (ZFSet.notMem_empty z m).elim

theorem markerExact (v : Slot → Obj P) (b : Z) (o : b.IsOrdinal)
    (s : (v .b =ᴮ name P b).atCond p) (h : (truth Shared.marker v).atCond p) :
    (v .x =ᴮ name P (stage ∅ b)).atCond p := by
  rw [Shared.marker,t_and,inf_at] at h
  let w := slots (name P ∅) (name P b) (v .x) (v .w)
  have c : (truth (checkM Slot.k Slot.b Slot.x Slot.w) w).atCond p := by
    apply truth_subst _ h.2
    intro i
    cases i
    · exact emptyExact _ _ h.1
    · exact s
    · exact eq_refl _ _
    · exact eq_refl _ _
  exact checkExact .k .b .x .w w (A := ∅) rfl rfl o c

end Singular.Absolute
end
