import Continuum.LiteralThreshold
import Continuum.OrdinalTest
import Continuum.OmittedNames

/-! # The test using the manuscript's literal edge relation on either domain -/

noncomputable section
namespace Continuum.BooleanTest
open Value

variable {P D : Type} [Preorder P]

theorem Universal.ordinal_value (i : Mu) (t : ℕ → Value P) :
    copyValue t (Presentation.K (Tags.rep i)) = ⨆ g, Eval.orderName i t g := by
  obtain ⟨e,h⟩ := Tags.represents i
  rw [universal_value]
  apply le_antisymm
  · apply iSup_le
    intro g
    apply le_iSup_of_le (fun a b => g a (e.symm b))
    rw [Eval.along e h]
    simp only [e.symm_apply_apply,le_refl]
  · apply iSup_le
    intro g
    rw [Eval.along e h]
    exact le_iSup_of_le (fun a b => g a (e b)) le_rfl

/-- For each fixed word, take the value that there is a coloring
with no monochromatic copy. This construction makes sense for any
index domain, including the one presented by a collapsed ordinal. -/
def omitValue (t : ℕ → Value P) (edge : D → D → D → Value P) :=
  ⨆ c : D → Mu → Value P,
    ((⨅ a, ⨆ v, c a v) ⊓
      (⨅ a, ⨅ v, ⨅ w, (c a v ⊓ c a w)ᶜ ⊔ Value.const P (v = w))) ⊓
    (⨆ v, ⨆ f : ℕ → D → Value P,
      (⨅ a, (Eval.active t a)ᶜ ⊔ ⨆ i, f a i) ⊓
      ((⨅ a, ⨅ i, (f a i)ᶜ ⊔ c i v) ⊓
        (Eval.injection f ⊓
          ⨅ a, ⨅ b, ⨅ d, ⨅ i, ⨅ j, ⨅ k,
            (Eval.edge t a b d ⊓ (f a i ⊓ (f b j ⊓ f d k)))ᶜ ⊔ edge i j k)))ᶜ

theorem omit_anti (t : ℕ → Value P) : Antitone (omitValue (D := D) t) := by
  intro u v l
  unfold omitValue
  refine iSup_mono fun c => inf_le_inf le_rfl (compl_le_compl ?_)
  refine iSup_mono fun b => iSup_mono fun f => inf_le_inf le_rfl
    (inf_le_inf le_rfl (inf_le_inf le_rfl ?_))
  exact iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ =>
    iInf_mono fun i => iInf_mono fun j => iInf_mono fun k => sup_le_sup le_rfl (l i j k)

theorem all_thresholds (t : ℕ → Value P) (x : D → Real P) :
    (⨅ δ, omitValue t (fun i j k => below (columns (x i) (x j) (x k)) δ)) =
    (⨅ δ, omitValue t (fun i j k => low (columns (x i) (x j) (x k)) δ)) := by
  apply le_antisymm
  · refine le_iInf fun δ => ?_
    obtain ⟨η,l⟩ := Test.bigger δ
    exact iInf_le_of_le η (omit_anti t (fun i j k => grow l _))
  · refine iInf_mono fun δ => omit_anti t ?_
    intro i j k
    simp only [below_eq]
    exact inf_le_right

def literalTest (P D : Type) [Preorder P] (i : Mu) : Value P :=
  ⨆ x : D → Real P, ⨆ t, ⨆ g, Eval.orderName i t g ⊓
    ⨅ δ, omitValue t (fun a b c => below (columns (x a) (x b) (x c)) δ)

theorem literal_eq (P : Type) [Preorder P] (i : Mu) :
    literalTest P Kappa i = Eval.ordinalTest P i := by
  unfold literalTest Eval.ordinalTest
  exact iSup_congr fun x => iSup_congr fun t => iSup_congr fun g =>
    congrArg (fun y => Eval.orderName i t g ⊓ y) (all_thresholds t x)

end Continuum.BooleanTest
end
