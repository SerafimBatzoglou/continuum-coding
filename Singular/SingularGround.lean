import SingularTable
import Continuum.OrdinalBinders
/-! The check map on arbitrary ground sets. This generalizes the finite
height ground_matrix proof in Continuum.LiftHeight. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.BoolSet
open Continuum SmallName Internal Language Value Cardinal Godel
open Language.Matrix (add)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p : P} {x y : Z}

def name (P : Type) [Preorder P] [Nonempty P] : Z → Obj P :=
  ZFSet.mem_wf.fix fun x rec => family (fun i : Height.Idx x =>
    rec (Height.enum x i).val (Height.enum x i).property)

theorem name_def (x : Z) :
    name P x = family (fun i : Height.Idx x => name P (Height.enum x i).val) := by
  rw [name,WellFounded.fix_eq]

theorem packed {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    (h : Height.At (Order.succ κ) x) : Packed κ (name P x) := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    rw [name_def]
    exact Packed.of_family inf _ ((Height.at_succ inf _).mp h).self fun j =>
      ih _ (Height.enum _ j).property (Height.down h (Height.enum _ j).property)

theorem name_mem (z : Obj P) (x : Z) :
    (z ∈ᴮ name P x).atCond p ↔ dense p (fun q => ∃ y ∈ x, (z =ᴮ name P y).atCond q) := by
  rw [name_def,family_mem]
  constructor
  · intro h q l
    obtain ⟨u,d,i,e⟩ := h q l
    exact ⟨u,d,_,(Height.enum x i).property,e⟩
  · intro h q l
    obtain ⟨u,d,y,m,e⟩ := h q l
    obtain ⟨i,k⟩ := (Height.enum x).surjective ⟨y,m⟩
    exact ⟨u,d,i,by rw [k]; exact e⟩

theorem inside (h : x ∈ y) (p : P) : (name P x ∈ᴮ name P y).atCond p :=
  (name_mem _ _).mpr fun q _ => ⟨q,le_rfl,x,h,eq_refl _ _⟩

theorem inj (h : (name P x =ᴮ name P y).atCond p) : x = y := by
  induction x using ZFSet.inductionOn generalizing y p with
  | _ x ih =>
    apply ZFSet.ext
    intro z
    constructor
    · intro m
      have a := mem_subst (eq_refl _ _) h (inside m p)
      obtain ⟨u,_,w,b,e⟩ := (name_mem _ _).mp a p le_rfl
      exact (ih z m e).symm ▸ b
    · intro m
      have a := mem_subst (eq_refl _ _) (eq_flip h) (inside m p)
      obtain ⟨u,_,w,b,e⟩ := (name_mem _ _).mp a p le_rfl
      exact (ih w b (eq_flip e)) ▸ b

theorem at_name (x y : Z) (p : P) :
    (name P x ∈ᴮ name P y).atCond p ↔ x ∈ y := by
  refine ⟨fun h => ?_,fun m => inside m p⟩
  obtain ⟨u,_,w,b,e⟩ := (name_mem _ _).mp h p le_rfl
  exact (inj e).symm ▸ b

theorem bounded (F : Language.Matrix α) (v : α → Z) (p : P) :
    (truth F (name P ∘ v)).atCond p ↔ F.eval belongs v := by
  induction F generalizing p with
  | mem => rw [truth,Language.Matrix.eval]; exact at_name ..
  | eq =>
    rw [truth,Language.Matrix.eval]
    exact ⟨inj,fun e => by rw [Function.comp_apply,Function.comp_apply,e]; exact eq_refl _ _⟩
  | and _ _ ih jh =>
    rw [truth,Language.Matrix.eval,inf_at,ih,jh]
  | neg _ ih =>
    rw [truth,Language.Matrix.eval]
    exact ⟨fun h u => h p le_rfl ((ih v p).mpr u),fun h q _ u => h ((ih v q).mp u)⟩
  | all a f ih =>
    have e (x : Z) : add (name P ∘ v) (name P x) = name P ∘ add v x := by
      funext i
      cases i <;> rfl
    rw [truth_all_family _ _ _ _ (name_def _),Language.Matrix.eval,all_at]
    simp only [e,ih]
    constructor
    · intro h x m
      obtain ⟨i,g⟩ := (Height.enum (v a)).surjective ⟨x,m⟩
      simpa only [g] using h i
    · exact fun h i => h _ (Height.enum _ i).property

theorem nameOrd (a : Ordinal.{0}) (p : P) :
    (name P a.toZFSet =ᴮ ground P a).atCond p := by
  induction a using WellFoundedLT.induction generalizing p with
  | ind a ih =>
    apply (Internal.eq_iff ..).mpr
    intro x q _
    rw [name_mem,mem_ground]
    constructor
    · intro h r l
      obtain ⟨u,d,y,m,e⟩ := h r l
      obtain ⟨b,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp m
      exact ⟨u,d,b,lt,eq_trans e (ih b lt u)⟩
    · intro h r l
      obtain ⟨u,d,b,lt,e⟩ := h r l
      exact ⟨u,d,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,eq_trans e (eq_flip (ih b lt u))⟩

end Singular.BoolSet
end
