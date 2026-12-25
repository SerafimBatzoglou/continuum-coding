import Continuum.TwoInputs
import Continuum.Unified

/-! # Ground parameters at every finite height -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
theorem wfV : WellFounded (FiniteHeight.mem (m := m)) := InvImage.wf (fun x : (V m) => x.val) ZFSet.mem_wf

def liftV (P : Type) [Preorder P] [Nonempty P] : (V m) → Obj P :=
  wfV.fix fun x rec => family (fun i : Idx x => rec (index x i).val (index x i).property)

theorem liftV_def (x : (V m)) :
    liftV P x = family (fun i : Idx x => liftV P (index x i).val) := by
  rw [liftV,WellFounded.fix_eq]

theorem liftV_packed (x : (V m)) : Packed (base m) (liftV P x) := by
  induction x using wfV.induction with
  | h x ih =>
    rw [liftV_def]
    exact Packed.of_family (aleph0_le_aleph _) _ (small x) fun j =>
      ih _ (index x j).property

theorem liftV_mem (z : Obj P) (x : (V m)) :
    (z ∈ᴮ liftV P x).atCond p ↔ dense p (fun q => ∃ y, FiniteHeight.mem y x ∧
      (z =ᴮ liftV P y).atCond q) := by
  rw [liftV_def,family_mem]
  constructor
  · intro h q l
    obtain ⟨u,d,i,e⟩ := h q l
    exact ⟨u,d,_,(index x i).property,e⟩
  · intro h q l
    obtain ⟨u,d,y,m,e⟩ := h q l
    obtain ⟨i,k⟩ := (index x).surjective ⟨y,m⟩
    exact ⟨u,d,i,by rw [k]; exact e⟩

theorem liftV_inside {x y : (V m)} (h : FiniteHeight.mem x y) (p : P) :
    (liftV P x ∈ᴮ liftV P y).atCond p :=
  liftV_mem _ _ |>.mpr fun q _ => ⟨q,le_rfl,x,h,eq_refl _ _⟩

theorem liftV_inj {x y : (V m)} (h : (liftV P x =ᴮ liftV P y).atCond p) : x = y := by
  induction x using wfV.induction generalizing y p with
  | h x ih =>
    apply FiniteHeight.ext
    intro z
    constructor
    · intro m
      have a := mem_subst (eq_refl _ _) h (liftV_inside m p)
      obtain ⟨u,_,w,b,e⟩ := (liftV_mem _ _).mp a p le_rfl
      exact (ih z m e).symm ▸ b
    · intro m
      have a := mem_subst (eq_refl _ _) (eq_flip h) (liftV_inside m p)
      obtain ⟨u,_,w,b,e⟩ := (liftV_mem _ _).mp a p le_rfl
      exact (ih w b (eq_flip e)) ▸ b

theorem liftV_at (x y : (V m)) (p : P) :
    (liftV P x ∈ᴮ liftV P y).atCond p ↔ FiniteHeight.mem x y := by
  refine ⟨fun h => ?_,fun m => liftV_inside m p⟩
  obtain ⟨u,_,w,b,e⟩ := (liftV_mem _ _).mp h p le_rfl
  exact (liftV_inj e).symm ▸ b

theorem ground_matrix (F : Language.Matrix α) (v : α → (V m)) (p : P) :
    (truth F (liftV P ∘ v)).atCond p ↔ F.eval FiniteHeight.mem v := by
  induction F generalizing p with
  | mem => rw [truth,Language.Matrix.eval]; exact liftV_at ..
  | eq =>
    rw [truth,Language.Matrix.eval]
    exact ⟨liftV_inj,fun e => by rw [Function.comp_apply,Function.comp_apply,e]; exact eq_refl _ _⟩
  | and _ _ ih jh =>
    rw [truth,Language.Matrix.eval,inf_at,ih,jh]
  | neg _ ih =>
    rw [truth,Language.Matrix.eval]
    exact ⟨fun h u => h p le_rfl ((ih v p).mpr u),fun h q _ u => h ((ih v q).mp u)⟩
  | all a f ih =>
    have e (x : (V m)) : add (liftV P ∘ v) (liftV P x) = liftV P ∘ add v x := by
      funext i
      cases i <;> rfl
    rw [truth_all_family _ _ _ _ (liftV_def _),Language.Matrix.eval,all_at]
    simp only [e,ih]
    constructor
    · intro h x m
      obtain ⟨i,g⟩ := (index (v a)).surjective ⟨x,m⟩
      simpa only [g] using h i
    · exact fun h i => h _ (index _ i).property

theorem liftV_ord (a : Ordinal.{0}) (s : a.card ≤ base m) (p : P) :
    (liftV P (ord a s) =ᴮ ground P a).atCond p := by
  induction a using WellFoundedLT.induction generalizing p with
  | ind a ih =>
    apply (Internal.eq_iff ..).mpr
    intro x q _
    rw [liftV_mem,mem_ground]
    constructor
    · intro h r l
      obtain ⟨u,d,y,m,e⟩ := h r l
      obtain ⟨b,lt,rfl⟩ := member_ord m
      exact ⟨u,d,b,lt,eq_trans e (ih b lt _ u)⟩
    · intro h r l
      obtain ⟨u,d,b,lt,e⟩ := h r l
      have sz := (Ordinal.card_le_card lt.le).trans s
      exact ⟨u,d,ord b sz,mem_ord.mpr lt,eq_trans e (eq_flip (ih b lt sz u))⟩

theorem cert_ground (v : α → (V m)) (φ : Existential α) (h : φ.holdsAt v) (p : P) :
    (cert (base m) (liftV P ∘ v) φ).atCond p := by
  obtain ⟨w,u⟩ := h
  refine pick_at (⟨_,liftV_packed w⟩ : Candidates (base m) P) ?_
  have e : add (liftV P ∘ v) (liftV P w) = liftV P ∘ add v w := by
    funext i
    cases i <;> rfl
  change (truth φ.check (add _ (liftV P w))).atCond _
  rw [e,ground_matrix]
  exact u

theorem liftV_pair (x y : V m) (p : P) :
    (liftV P (FiniteHeight.pair x y) =ᴮ bSet.pair (liftV P x) (liftV P y)).atCond p := by
  let v := add (add (fun _ : Unit => y) x) (FiniteHeight.pair x y)
  have t := ground_matrix (Language.Matrix.pair none (some none) (some (some ()))) v p
  rw [truth_pair,Language.Matrix.eval_pair] at t
  exact t.mpr (pair_valid ..)

theorem cardNat (n : ℕ) : (n : Ordinal.{0}).card ≤ base m :=
  (Ordinal.card_le_card (Ordinal.natCast_lt_omega0 n).le).trans
    (Ordinal.card_omega0.le.trans (aleph0_le_aleph _))

end Continuum.FiniteHeight.Values
end
