import Continuum.AdjustedMovesValue

/-! # The fixed membership test computes the Boolean prescription after adjustment -/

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
open Hereditary
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}
open BooleanTest BooleanTest.Eval Addresses
variable {s t f g w r z : Γ → H} (o : C.Ref (fun _ => O))
    (M' : C.Ref (fun _ => M)) (K' : C.Ref (fun _ => K))
    (T : C.Ref t) (S : C.Ref s) {δ : Γ → Mu} (D : C.Ref (fun γ => m (δ γ)))
    (R : C.Ref r) (W : C.Ref w) (F : C.Ref f) (A : C.Ref g) (Z : C.Ref z)
    (v : C.Slot → Obj P)

theorem move_value (cap : CollectsAt (width 2) P) (ho : v o.slot = ground P Ordinal.omega0)
    (hm : v M'.slot = ground P (ℵ₁ : Cardinal.{0}).ord) (hk : v K'.slot = ground P (height 2).ord)
    (δ' : Mu) (hd : v D.slot = below P _ δ') :
    val v (Block.move o M' K' T S δ D R W Z).formula =
      legal (word (v T.slot)) (edgesAt (reals (v S.slot)) δ') (dye (v R.slot)) (v W.slot) (v Z.slot) := by
  let F := (C.last id).up id
  let A := (C.bind id).last id
  let named := ((Z.up id).up id).pair F A
  let O₁ := (o.up id).up id
  let M₁ := (M'.up id).up id
  let K₁ := (K'.up id).up id
  let T₁ := (T.up id).up id
  let S₁ := (S.up id).up id
  let D₁ := (D.up id).up id
  let R₁ := (R.up id).up id
  let W₁ := (W.up id).up id
  let con := Block.conflict O₁ M₁ K₁ R₁ F
  let bad := Block.failure O₁ M₁ K₁ T₁ S₁ (fun z => δ z.1.1) D₁ F
  let cont := Block.step O₁ K₁ T₁ W₁ F A
  change cert _ v (.ex (.ex ((Existential.fromBounded named.formula).and
    (con.formula.or (bad.formula.or cont.formula))))) = _
  rw [cert_ex _ (infinite 2),legal]
  apply iSup_congr
  intro f
  rw [cert_ex _ (infinite 2)]
  apply iSup_congr
  intro x
  let env := add (add v f.val) x.val
  rw [cert_and _ (infinite 2),cert_fromBounded _ (infinite 2),cert_or,cert_or,Adjusted.Game.move]
  have a := conflict_value env O₁ M₁ K₁ R₁ F ho hm hk
  have b := failure_value O₁ M₁ K₁ T₁ S₁ (δ := fun z => δ z.1.1) D₁ F env cap ho hm hk δ' hd
  have d := step_value O₁ K₁ T₁ W₁ F A env cap ho hk
  apply congrArg₂ (· ⊓ ·)
  · simp only [named,Context.Ref.pair,truth_pair]
    rfl
  · exact congrArg₂ (· ⊔ ·) a (congrArg₂ (· ⊔ ·) b d)

theorem tree_value (cap : CollectsAt (width 2) P) (ho : v o.slot = ground P Ordinal.omega0)
    (hm : v M'.slot = ground P (ℵ₁ : Cardinal.{0}).ord) (hk : v K'.slot = ground P (height 2).ord)
    (δ' : Mu) (hd : v D.slot = below P _ δ') (small : Packed (width 2) (v W.slot)) :
    val v (Block.tree o M' K' T S δ D R W).formula =
      begins (v W.slot) ⊓ moves (word (v T.slot)) (edgesAt (reals (v S.slot)) δ')
        (dye (v R.slot)) (v W.slot) := by
  let F := (C.last id).up id
  let A := (C.bind id).last id
  let init := Block.empty ((o.up id).up id) ((K'.up id).up id) F
  let root := (((W.up id).up id).link F A).and init
  let test := Block.move (o.up id) (M'.up id) (K'.up id) (T.up id) (S.up id) (fun z => δ z.1)
    (D.up id) (R.up id) (W.up id) (C.last id)
  change cert _ v ((Existential.ex (.ex (.fromBounded root.formula))).and
    (.all W.slot test.formula)) = _
  rw [cert_and _ (infinite 2),cert_all_at _ (infinite 2) cap _ small]
  apply congrArg₂ (· ⊓ ·)
  · rw [cert_ex _ (infinite 2),begins]
    apply iSup_congr
    intro f
    rw [cert_ex _ (infinite 2)]
    apply iSup_congr
    intro y
    rw [cert_fromBounded _ (infinite 2)]
    have h := empty_value (add (add v f.val) y.val) ((o.up id).up id) ((K'.up id).up id) F ho hk
    simp only [root,Context.Bounded.and,t_and,Context.Ref.link,truth_link]
    exact congrArg₂ (· ⊓ ·) rfl h
  · unfold moves
    apply iInf_congr
    intro z
    have h := move_value (o.up id) (M'.up id) (K'.up id) (T.up id) (S.up id) (δ := fun z => δ z.1)
      (D.up id) (R.up id) (W.up id) (C.last id) (add v z) cap ho hm hk δ' hd
    exact congrArg ((z ∈ᴮ v W.slot)ᶜ ⊔ ·) h

theorem omission_value (cap : CollectsAt (width 2) P) (ho : v o.slot = ground P Ordinal.omega0)
    (hm : v M'.slot = ground P (ℵ₁ : Cardinal.{0}).ord) (hk : v K'.slot = ground P (height 2).ord)
    (δ' : Mu) (hd : v D.slot = below P _ δ') :
    val v (Block.omission o M' K' T S δ D).formula =
      Adjusted.Game.omission (v T.slot) (v S.slot) δ' := by
  let F := C.last id
  let W := (C.bind id).last id
  let cert' := Block.tree ((o.up id).up id) ((M'.up id).up id) ((K'.up id).up id)
    ((T.up id).up id) ((S.up id).up id) (fun z => δ z.1.1) ((D.up id).up id) (F.up id) W
  let correct := Block.total (M'.up id) (K'.up id) F
  change cert _ v (.ex ((Existential.fromBounded correct.formula).and (.ex cert'.formula))) = _
  rw [cert_ex _ (infinite 2),Adjusted.Game.omission]
  apply iSup_congr
  intro r
  rw [cert_and _ (infinite 2),cert_fromBounded _ (infinite 2),cert_ex _ (infinite 2),Adjusted.Game.witness]
  apply congrArg₂ (· ⊓ ·)
  · exact total_value (add v r.val) (M'.up id) (K'.up id) F hm hk
  · apply iSup_congr
    intro z
    have h := tree_value ((o.up id).up id) ((M'.up id).up id) ((K'.up id).up id)
      ((T.up id).up id) ((S.up id).up id) (δ := fun z => δ z.1.1) ((D.up id).up id)
      (F.up id) W (add (add v r.val) z.val) cap ho hm hk δ' hd z.property
    exact h

theorem omitAt_value (cap : CollectsAt (width 2) P) (i : Mu) (t s : Bag P) (δ : Mu) :
    val (inputs i t.val s.val δ) omitAt = Adjusted.Game.omission t.val s.val δ := by
  have e := omission_value (C := testRow) (((SmallName.Compiled.o.up id).up id).up m)
    (((c.up id).up id).up m) (((d.up id).up id).up m) (((base.last id).up id).up m)
    ((pres.last id).up m) (δ := Prod.snd) (data.last m)
    (inputs i t.val s.val δ) cap rfl rfl rfl δ rfl
  exact e

theorem body_eq (cap : CollectsAt (width 2) P) (i : Mu) : body P i = Adjusted.Game.test P i := by
  unfold body Adjusted.Game.test
  apply iSup_congr
  intro t
  apply iSup_congr
  intro s
  exact congrArg₂ (· ⊓ ·) (present_value i cap t) (iInf_congr (omitAt_value cap i t s))

/-- The original syntax at any larger witness bound with local collection. -/
theorem uniform_value (i : Mu) {ρ : Cardinal.{0}} (big : width 2 ≤ ρ)
    (cover : ∀ I : Type, #I ≤ width 2 → Nonempty (Preparation.Batch.Hits P (height 2) I))
    (inner : CollectsAt (width 2) P) (outer : CollectsAt ρ P) :
    cert ρ (args P i) TestFormula.uniform = Preparation.Batch.Arrays.test P i := by
  refine (Preparation.Batch.guarded (args P i) TestFormula.formula Assembly.Bit.k
    (κ := height 2) rfl (infinite 2) (height_le 2) big cover inner outer).trans ?_
  exact (evaluate inner i).trans ((body_eq inner i).trans (Adjusted.Game.game_eq inner i))

end Continuum.Adjusted.Compiled
end
