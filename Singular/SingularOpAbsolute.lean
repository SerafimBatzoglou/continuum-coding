import SingularRawComplete
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

theorem opExact (i : Op) (d a b c : α) (v : α → Obj P)
    (x' : v a = name P A) (y' : v b = name P B)
    (H : ∀ q ≤ p, Room (v d) q) (hx : Has (v d) p A) (hy : Has (v d) p B)
    (hz : (v c ∈ᴮ v d).atCond p)
    (h : (truth (opM i d a b c) v).atCond p) :
    (v c =ᴮ name P (op i A B)).atCond p := by
  apply (Internal.eq_iff ..).mpr
  intro x q l
  constructor
  · intro m
    have y := (H q l).down (Value.down _ l hz) m
    have e := allAt _ _ _ (Value.down _ l h) y
    rw [equivM,t_and,inf_at,truth_imp,truth_imp] at e
    have t := (imp_at ..).mp e.1 q le_rfl m
    apply (name_mem ..).mpr
    intro r k
    obtain ⟨s,u,z,g,f⟩ := soundRaw _ _ _ _ _ _ (A := A) (B := B)
      (by exact x') (by exact y') (Value.down _ k t)
    exact ⟨s,u,z,(op_mem _).mpr g,f⟩
  · intro m
    apply Value.regular
    intro r k
    obtain ⟨s,u,z,g,f⟩ := (name_mem ..).mp m r k
    have e := u.trans (k.trans l)
    have t := (op_mem _).mp g
    have y := (H s e).closed (Value.down _ e hx) (Value.down _ e hy) i t
    have a' := allAt _ _ _ (Value.down _ e h) (show (name P z ∈ᴮ v d).atCond s from y)
    rw [equivM,t_and,inf_at,truth_imp,truth_imp] at a'
    have w := completeRaw i (some d) (some a) (some b) none (add v (name P z))
      (A := A) (B := B) x' y' rfl (H s e) (Value.down _ e hx) t
    exact ⟨s,u,mem_subst (eq_flip f) (eq_refl _ _) ((imp_at ..).mp a'.2 s le_rfl w)⟩

theorem eachAt (l : List Op) (d : α) (f : Op → Language.Matrix α) (v : α → Obj P) :
    (truth (each l d f) v).atCond p ↔ ∀ i ∈ l, (truth (f i) v).atCond p := by
  induction l with
  | nil => exact ⟨fun _ _ n => (List.not_mem_nil n).elim,fun _ => eq_refl _ _⟩
  | cons i l ih =>
    change (truth ((f i).and (each l d f)) v).atCond p ↔ _
    rw [t_and,inf_at,ih,List.forall_mem_cons]

theorem someOpAt (d : α) (f : Op → Language.Matrix α) (v : α → Obj P)
    (h : (truth (anyOp d f) v).atCond p) : ∃ q ≤ p, ∃ i, (truth (f i) v).atCond q := by
  by_contra! e
  rw [anyOp,t_neg] at h
  apply h p le_rfl
  apply (eachAt ..).mpr
  intro i _
  rw [t_neg]
  exact fun q l => e q l i

end Singular.Absolute
end
