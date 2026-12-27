import OmegaAD.Support

/-! The old certificate theorem. All positive bits are absolute. The only
preservation input is for ordinary Suslin products on the indicated side. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Value Forcing Logic Pattern

def Paints (e : Table) (T : I → Ground) (f : Paint) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → n ≤ 5 → ∀ v : Vec I n, StrictMono v → ¬source e (supp v) →
    ∀ a x b y, (∀ j, (T (v j)).below a (x j) b (y j)) → f n v a x ≠ f n v b y

def Survive (e : Table) (T : I → Ground) (P : Type) [Preorder P] : Prop :=
  ∀ (n : ℕ), 1 ≤ n → n ≤ 5 → ∀ v : Vec I n, StrictMono v → source e (supp v) →
    Sus (level (fun i => (T i).name P) v) = ⊤

variable {P : Type} [Preorder P] {e : Table} {T : I → Ground} {f : Paint} {n : ℕ}

theorem old_special (h : Paints e T f) (pos : 1 ≤ n) (sm : n ≤ 5)
    {v : Vec I n} (m : StrictMono v) (k : ¬source e (supp v)) :
    special (level (fun i => (T i).name P) v)
      (color (Forcing.check P (bits e T f)) v) = ⊤ := by
  rw [color_bits]
  apply Value.ext
  intro p
  refine iff_of_true ?_ True.intro
  simp only [special,all_at,inf_at,imp_at]
  constructor
  · exact fun _ _ _ _ _ => (some_at ..).mpr fun r _ => ⟨r,le_rfl,_,rfl⟩
  · intro a x b y z q _ u
    exact h n pos sm v m k a x b y ((all_at ..).mp u.1)
      (Eq.trans (Eq.symm u.2.1) u.2.2)

theorem old_stage (h : Paints e T f) (r : Survive e T P) (pos : 1 ≤ n) (sm : n ≤ 5)
    (Y : Forcing.Name P) :
    stage n (Forcing.check P (bits e T f)) Y = ⊤ := by
  apply Value.ext
  intro p
  refine iff_of_true ((all_at ..).mpr ?_) True.intro
  intro v
  unfold ordinary
  apply (imp_at ..).mpr
  intro q _ g
  change StrictMono v at g
  rw [tag_bits e T f pos sm g,read_bits]
  constructor
  · apply (imp_at ..).mpr
    intro z _ t
    have H := r n pos sm v g t
    have d : (Sus (level (fun i => (T i).name P) v)).atCond z := by rw [H]; trivial
    exact (all_at ..).mp d Y
  · by_cases t : source e (supp v)
    · exact fun s _ => ⟨s,le_rfl,Or.inl t⟩
    · rw [old_special h pos sm g t,sup_top_eq]
      trivial

theorem certificate (h : Paints e T f) (r : Survive e T P) :
    valid tests (Forcing.check P (bits e T f)) = ⊤ := by
  apply Logic.old (e := e) (fun a b c d _ => bit4 _ _ _ a b c d) (bit6 _ _ _)
  intro Y
  have reg : regular (read (Forcing.check P (bits e T f))) = ⊤ := by
    rw [read_bits,regular]
    simp only [Ground.normal,iInf_top]
  change regular _ ⊓ (stage 1 _ Y ⊓ (stage 2 _ Y ⊓ (stage 3 _ Y ⊓
    (stage 4 _ Y ⊓ stage 5 _ Y)))) = ⊤
  rw [reg,old_stage (n := 1) h r (by decide) (by decide),
    old_stage (n := 2) h r (by decide) (by decide),old_stage (n := 3) h r (by decide) (by decide),
    old_stage (n := 4) h r (by decide) (by decide),old_stage (n := 5) h r (by decide) (by decide)]
  simp

end OmegaAD.Tree
