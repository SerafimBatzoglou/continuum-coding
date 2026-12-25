import Continuum.OrdinalBinders

/-! # Ground parameters inside the Boolean membership compiler -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}

namespace Compiled
open Hereditary

theorem wfH : WellFounded Hereditary.mem := InvImage.wf (fun x : H => x.val) ZFSet.mem_wf

def liftH (P : Type) [Preorder P] [Nonempty P] : H → Obj P :=
  wfH.fix fun x rec => family (fun i : Idx x => rec (index x i).val (index x i).property)

theorem liftH_def (x : H) :
    liftH P x = family (fun i : Idx x => liftH P (index x i).val) := by
  rw [liftH,WellFounded.fix_eq]

theorem liftH_packed (x : H) : Packed (ℵ_ 2) (liftH P x) := by
  induction x using wfH.induction with
  | h x ih =>
    rw [liftH_def]
    exact Packed.of_family (aleph0_le_aleph _) _ (small x) fun j =>
      ih _ (index x j).property

theorem liftH_mem (z : Obj P) (x : H) :
    (z ∈ᴮ liftH P x).atCond p ↔ dense p (fun q => ∃ y, Hereditary.mem y x ∧
      (z =ᴮ liftH P y).atCond q) := by
  rw [liftH_def,family_mem]
  constructor
  · intro h q l
    obtain ⟨u,d,i,e⟩ := h q l
    exact ⟨u,d,_,(index x i).property,e⟩
  · intro h q l
    obtain ⟨u,d,y,m,e⟩ := h q l
    obtain ⟨i,k⟩ := (index x).surjective ⟨y,m⟩
    exact ⟨u,d,i,by rw [k]; exact e⟩

theorem liftH_inside {x y : H} (h : Hereditary.mem x y) (p : P) :
    (liftH P x ∈ᴮ liftH P y).atCond p :=
  liftH_mem _ _ |>.mpr fun q _ => ⟨q,le_rfl,x,h,eq_refl _ _⟩

theorem liftH_inj {x y : H} (h : (liftH P x =ᴮ liftH P y).atCond p) : x = y := by
  induction x using wfH.induction generalizing y p with
  | h x ih =>
    apply Hereditary.ext
    intro z
    constructor
    · intro m
      have a := mem_subst (eq_refl _ _) h (liftH_inside m p)
      obtain ⟨u,_,w,b,e⟩ := (liftH_mem _ _).mp a p le_rfl
      exact (ih z m e).symm ▸ b
    · intro m
      have a := mem_subst (eq_refl _ _) (eq_flip h) (liftH_inside m p)
      obtain ⟨u,_,w,b,e⟩ := (liftH_mem _ _).mp a p le_rfl
      exact (ih w b (eq_flip e)) ▸ b

theorem liftH_at (x y : H) (p : P) :
    (liftH P x ∈ᴮ liftH P y).atCond p ↔ Hereditary.mem x y := by
  refine ⟨fun h => ?_,fun m => liftH_inside m p⟩
  obtain ⟨u,_,w,b,e⟩ := (liftH_mem _ _).mp h p le_rfl
  exact (liftH_inj e).symm ▸ b

theorem ground_matrix (F : Language.Matrix α) (v : α → H) (p : P) :
    (truth F (liftH P ∘ v)).atCond p ↔ F.eval Hereditary.mem v := by
  induction F generalizing p with
  | mem => rw [truth,Language.Matrix.eval]; exact liftH_at ..
  | eq =>
    rw [truth,Language.Matrix.eval]
    exact ⟨liftH_inj,fun e => by rw [Function.comp_apply,Function.comp_apply,e]; exact eq_refl _ _⟩
  | and _ _ ih jh =>
    rw [truth,Language.Matrix.eval,inf_at,ih,jh]
  | neg _ ih =>
    rw [truth,Language.Matrix.eval]
    exact ⟨fun h u => h p le_rfl ((ih v p).mpr u),fun h q _ u => h ((ih v q).mp u)⟩
  | all a f ih =>
    have e (x : H) : add (liftH P ∘ v) (liftH P x) = liftH P ∘ add v x := by
      funext i
      cases i <;> rfl
    rw [truth_all_family _ _ _ _ (liftH_def _),Language.Matrix.eval,all_at]
    simp only [e,ih]
    constructor
    · intro h x m
      obtain ⟨i,g⟩ := (index (v a)).surjective ⟨x,m⟩
      simpa only [g] using h i
    · exact fun h i => h _ (index _ i).property

theorem liftH_ord (a : Ordinal.{0}) (s : a.card ≤ ℵ_ 2) (p : P) :
    (liftH P (ord a s) =ᴮ ground P a).atCond p := by
  induction a using WellFoundedLT.induction generalizing p with
  | ind a ih =>
    apply (Internal.eq_iff ..).mpr
    intro x q _
    rw [liftH_mem,mem_ground]
    constructor
    · intro h r l
      obtain ⟨u,d,y,m,e⟩ := h r l
      obtain ⟨b,lt,rfl⟩ := member_ord m
      exact ⟨u,d,b,lt,eq_trans e (ih b lt _ u)⟩
    · intro h r l
      obtain ⟨u,d,b,lt,e⟩ := h r l
      have sz := (Ordinal.card_le_card lt.le).trans s
      exact ⟨u,d,ord b sz,mem_ord.mpr lt,eq_trans e (eq_flip (ih b lt sz u))⟩

end Compiled

end Continuum.SmallName
end
