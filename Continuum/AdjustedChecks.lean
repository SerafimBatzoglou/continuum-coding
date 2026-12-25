import Continuum.AdjustedSource

/-! # Local tests for partial embeddings over the adjusted vertex set -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Adjusted.Compiled
open Cardinal Value Language bSet SmallName SmallName.Internal
open Language.Matrix (add)
open Preparation.Batch (width height infinite height_le)
open Preparation.Batch.Arrays (Domain edgesAt)
open SmallName.Compiled (t_mem t_eq t_neg t_and nat_eq slot_eq slot_mem const_neg const_and
  liftH liftH_mem liftH_ord ground_matrix base pres data testRow present omitAt shape c d)
open BooleanTest.Game (pick_at left_at right_at)
open Game

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}
open Hereditary Addresses BooleanTest BooleanTest.Eval
variable {Γ : Type 1} {C : Context Γ} {f g r s : Γ → H} (v : C.Slot → Obj P)
    (o : C.Ref (fun _ => O)) (m' : C.Ref (fun _ => M)) (k' : C.Ref (fun _ => K))
    (R : C.Ref r) (F : C.Ref f)

theorem empty_value (ho : v o.slot = ground P Ordinal.omega0)
    (hk : v k'.slot = ground P (height 2).ord) :
    truth (Block.empty o k' F).formula v = blank (v F.slot) := by
  change truth (.all o.slot (.all (some k'.slot)
    (.neg (.link (some (some F.slot)) (some none) none)))) v = _
  rw [ball (naturals P) _ _ _ ho]
  unfold blank
  apply iInf_congr
  intro i
  rw [ball (kap P)]
  case h => exact hk
  simp only [t_neg,truth_link]
  rfl

theorem next_value {i : Γ → ℕ} {u : Γ → Kappa}
    (I : C.Ref (fun γ => nat (i γ))) (U : C.Ref (fun γ => k (u γ))) (G : C.Ref g)
    (ho : v o.slot = ground P Ordinal.omega0) (hk : v k'.slot = ground P (height 2).ord)
    (n : ℕ) (a : Domain) (hn : v I.slot = ground P n) (ha : v U.slot = vtx a) :
    truth (Block.nextCode (i := i) (u := u) o k' F I U G).formula v =
      submove (v F.slot) n a (v G.slot) := by
  change truth (.all o.slot (.all (some k'.slot)
    ((Language.Matrix.link (some (some G.slot)) (some none) none).imp
      ((Language.Matrix.link (some (some F.slot)) (some none) none).or
        ((Language.Matrix.eq (some none) (some (some I.slot))).and
          (.eq none (some (some U.slot)))))))) v = _
  rw [ball (naturals P) _ _ _ ho]
  unfold submove
  apply iInf_congr
  intro j
  rw [ball (kap P)]
  case h => exact hk
  simp only [truth_imp,truth_or,truth_link,t_and,t_eq,Language.Matrix.add_none,
    Language.Matrix.add_some,hn,ha,vtx,nat_eq,SmallName.Compiled.slot_eq,const_and]
  rfl

theorem total_value (hm : v m'.slot = ground P (ℵ₁ : Cardinal.{0}).ord)
    (hk : v k'.slot = ground P (height 2).ord) :
    truth (Block.total m' k' F).formula v = Preparation.Batch.Arrays.Eval.coloring (dye (v F.slot)) := by
  change truth (.all k'.slot (Language.Matrix.ex (some m'.slot)
    ((Language.Matrix.link (some (some F.slot)) (some none) none).and
      (.all (some (some m'.slot))
        ((Language.Matrix.link (some (some (some F.slot))) (some (some none)) none).imp
          (.eq (some none) none)))))) v = _
  rw [ball (kap P) _ _ _ hk]
  have e (i : Domain) : add v (vtx i) (some m'.slot) = ground P (ℵ₁ : Cardinal.{0}).ord := hm
  simp only [bex (mu P) _ _ _ (e _),t_and,truth_link]
  have g (i : Domain) (a : Mu) :
      add (add v (vtx i)) (hue a) (some (some m'.slot)) = ground P (ℵ₁ : Cardinal.{0}).ord := hm
  simp only [ball (mu P) _ _ _ (g _ _),truth_imp,truth_link,t_eq,Language.Matrix.add_none,
    Language.Matrix.add_some,SmallName.Compiled.slot_eq]
  change (⨅ i, ⨆ a, dye (v F.slot) i a ⊓
      ⨅ b, (dye (v F.slot) i b)ᶜ ⊔ Value.const P (a = b)) = _
  apply Value.ext
  intro p
  rw [all_at,Preparation.Batch.Arrays.Eval.coloring_at]
  constructor
  · intro h
    constructor
    · intro i
      rw [some_at]
      intro q l
      obtain ⟨z,d,a,m,_⟩ := (some_at ..).mp (h i) q l
      exact ⟨z,d,a,m⟩
    · intro q l i a b x y
      obtain ⟨z,d,j,_,g⟩ := (some_at ..).mp (h i) q l
      have eq (u) (m : (dye (v F.slot) i u).atCond q) : j = u :=
        (imp_at ..).mp ((all_at ..).mp g u) z le_rfl (Value.down _ d m)
      exact (eq a x).symm.trans (eq b y)
  · intro h i
    rw [some_at]
    intro q l
    obtain ⟨z,d,a,m⟩ := (some_at ..).mp (h.1 i) q l
    exact ⟨z,d,a,m,(all_at ..).mpr fun b => (imp_at ..).mpr fun r k =>
      h.single r (k.trans (d.trans l)) i a b (Value.down _ k m)⟩

theorem conflict_value (ho : v o.slot = ground P Ordinal.omega0)
    (hm : v m'.slot = ground P (ℵ₁ : Cardinal.{0}).ord)
    (hk : v k'.slot = ground P (height 2).ord) :
    cert (width 2) v (Block.conflict o m' k' R F).formula =
      Adjusted.Game.conflict (dye (v R.slot)) (v F.slot) := by
  simp only [Block.conflict,Block.different,Block.kEq,Context.Bounded.congr,
    Context.Bounded.code,Context.Bounded.neg,Context.Bounded.and,Context.Bounded.or,
    Context.Domain.ex,Context.Ref.eq,Context.Ref.link,Context.Ref.up,Context.last,Context.Domain.up,
    Block.kap,Block.mu,Codec.domain,Codec.naturals,cert_fromBounded _ (infinite 2)]
  simp (disch := simp only [Language.Matrix.add_some,ho,hm,hk]) only [bex (naturals P),bex (kap P),
    bex (mu P),t_and,t_eq,truth_link,t_neg,truth_or,Language.Matrix.add_none,
    Language.Matrix.add_some,nat_eq,SmallName.Compiled.slot_eq,const_neg,const_and]
  rfl
end Continuum.Adjusted.Compiled
end
