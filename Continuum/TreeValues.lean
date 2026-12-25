import Continuum.TreeMoves

/-! # The membership matrix checks exactly the Boolean omission certificates -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}
namespace Compiled
open Hereditary BooleanTest.Game
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}
open BooleanTest BooleanTest.Eval Addresses
variable {s t f g w r z : Γ → H} (o : C.Ref (fun _ => O))
    (M' : C.Ref (fun _ => M)) (K' : C.Ref (fun _ => K))
    (T : C.Ref t) (S : C.Ref s) {δ : Γ → Mu} (D : C.Ref (fun γ => m (δ γ)))
    (R : C.Ref r) (W : C.Ref w) (F : C.Ref f) (A : C.Ref g) (Z : C.Ref z)
    (v : C.Slot → Obj P)

theorem move_value (cap : Collects (ℵ_ 2) P) (ho : v o.slot = ground P Ordinal.omega0)
    (hm : v M'.slot = ground P (ℵ₁ : Cardinal.{0}).ord) (hk : v K'.slot = ground P (ℵ_ 2).ord)
    (δ' : Mu) (hd : v D.slot = below P _ δ') :
    val v (Block.move o M' K' T S δ D R W Z).formula =
      legal (word (v T.slot)) (edges (reals (v S.slot)) δ') (dye (v R.slot)) (v W.slot) (v Z.slot) := by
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
  rw [cert_ex _ Packing.bk,legal]
  apply iSup_congr
  intro f
  rw [cert_ex _ Packing.bk]
  apply iSup_congr
  intro x
  let env := add (add v f.val) x.val
  rw [cert_and _ Packing.bk,cert_fromBounded _ Packing.bk,cert_or,cert_or,Game.move]
  have a := conflict_value env O₁ M₁ K₁ R₁ F ho hm hk
  have b := failure_value O₁ M₁ K₁ T₁ S₁ (δ := fun z => δ z.1.1) D₁ F env cap ho hm hk δ' hd
  have d := step_value O₁ K₁ T₁ W₁ F A env cap ho hk
  apply congrArg₂ (· ⊓ ·)
  · simp only [named,Context.Ref.pair,truth_pair]
    rfl
  · exact congrArg₂ (· ⊔ ·) a (congrArg₂ (· ⊔ ·) b d)

theorem tree_value (cap : Collects (ℵ_ 2) P) (ho : v o.slot = ground P Ordinal.omega0)
    (hm : v M'.slot = ground P (ℵ₁ : Cardinal.{0}).ord) (hk : v K'.slot = ground P (ℵ_ 2).ord)
    (δ' : Mu) (hd : v D.slot = below P _ δ') (small : Packed (ℵ_ 2) (v W.slot)) :
    val v (Block.tree o M' K' T S δ D R W).formula =
      begins (v W.slot) ⊓ moves (word (v T.slot)) (edges (reals (v S.slot)) δ')
        (dye (v R.slot)) (v W.slot) := by
  let F := (C.last id).up id
  let A := (C.bind id).last id
  let init := Block.empty ((o.up id).up id) ((K'.up id).up id) F
  let root := (((W.up id).up id).link F A).and init
  let test := Block.move (o.up id) (M'.up id) (K'.up id) (T.up id) (S.up id) (fun z => δ z.1)
    (D.up id) (R.up id) (W.up id) (C.last id)
  change cert _ v ((Existential.ex (.ex (.fromBounded root.formula))).and
    (.all W.slot test.formula)) = _
  rw [cert_and _ Packing.bk,cert_all _ Packing.bk cap _ small]
  apply congrArg₂ (· ⊓ ·)
  · rw [cert_ex _ Packing.bk,begins]
    apply iSup_congr
    intro f
    rw [cert_ex _ Packing.bk]
    apply iSup_congr
    intro y
    rw [cert_fromBounded _ Packing.bk]
    have h := empty_value (add (add v f.val) y.val) ((o.up id).up id) ((K'.up id).up id) F ho hk
    simp only [root,Context.Bounded.and,t_and,Context.Ref.link,truth_link]
    exact congrArg₂ (· ⊓ ·) rfl h
  · unfold moves
    apply iInf_congr
    intro z
    have h := move_value (o.up id) (M'.up id) (K'.up id) (T.up id) (S.up id) (δ := fun z => δ z.1)
      (D.up id) (R.up id) (W.up id) (C.last id) (add v z) cap ho hm hk δ' hd
    exact congrArg ((z ∈ᴮ v W.slot)ᶜ ⊔ ·) h

theorem omission_value (cap : Collects (ℵ_ 2) P) (ho : v o.slot = ground P Ordinal.omega0)
    (hm : v M'.slot = ground P (ℵ₁ : Cardinal.{0}).ord) (hk : v K'.slot = ground P (ℵ_ 2).ord)
    (δ' : Mu) (hd : v D.slot = below P _ δ') :
    val v (Block.omission o M' K' T S δ D).formula =
      Game.omission (v T.slot) (v S.slot) δ' := by
  let F := C.last id
  let W := (C.bind id).last id
  let cert' := Block.tree ((o.up id).up id) ((M'.up id).up id) ((K'.up id).up id)
    ((T.up id).up id) ((S.up id).up id) (fun z => δ z.1.1) ((D.up id).up id) (F.up id) W
  let correct := Block.total (M'.up id) (K'.up id) F
  change cert _ v (.ex ((Existential.fromBounded correct.formula).and (.ex cert'.formula))) = _
  rw [cert_ex _ Packing.bk,Game.omission]
  apply iSup_congr
  intro r
  rw [cert_and _ Packing.bk,cert_fromBounded _ Packing.bk,cert_ex _ Packing.bk,Game.witness]
  apply congrArg₂ (· ⊓ ·)
  · exact total_value (add v r.val) (M'.up id) (K'.up id) F hm hk
  · apply iSup_congr
    intro z
    have h := tree_value ((o.up id).up id) ((M'.up id).up id) ((K'.up id).up id)
      ((T.up id).up id) ((S.up id).up id) (δ := fun z => δ z.1.1) ((D.up id).up id)
      (F.up id) W (add (add v r.val) z.val) cap ho hm hk δ' hd z.property
    exact h

theorem omitAt_value (cap : Collects (ℵ_ 2) P) (i : Mu) (t s : Bag P) (δ : Mu) :
    val (inputs i t.val s.val δ) omitAt = Game.omission t.val s.val δ := by
  have e := omission_value (C := testRow) (((Compiled.o.up id).up id).up m)
    (((c.up id).up id).up m) (((d.up id).up id).up m) (((base.last id).up id).up m)
    ((pres.last id).up m) (δ := Prod.snd) (data.last m)
    (inputs i t.val s.val δ) cap rfl rfl rfl δ rfl
  exact e

theorem body_eq (cap : Collects (ℵ_ 2) P) (i : Mu) : body P i = Game.test P i := by
  unfold body Game.test
  apply iSup_congr
  intro t
  apply iSup_congr
  intro s
  exact congrArg₂ (· ⊓ ·) (present_value i cap t) (iInf_congr (omitAt_value cap i t s))

/-- The very same formula at all admissible heights, with the inner
and outer quantifiers evaluated on the full Boolean universe. -/
theorem test_eq_of_bound (cap : Collects (ℵ_ 2) P) {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) (i : Mu) :
    existsIn (args P i) TestFormula.uniform (hereditary χ) = Eval.ordinalTest P i :=
  (at_height cap hχ i).trans ((body_eq cap i).trans (Game.test_value cap i))

theorem test_in_V_of_bound (cap : Collects (ℵ_ 2) P) (i : Mu) :
    existsIn (args P i) TestFormula.uniform (fun _ => ⊤) = Eval.ordinalTest P i := by
  exact (guard_in (args P i) TestFormula.formula Assembly.Bit.k rfl Packing.bk cap _
    (fun _ _ => rfl)).trans ((cert_eq _ Packing.bk cap _).trans
    ((evaluate cap i).trans ((body_eq cap i).trans (Game.test_value cap i))))

theorem test_eq (ccc : CCC P) {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) (i : Mu) :
    existsIn (args P i) TestFormula.uniform (hereditary χ) = Eval.ordinalTest P i :=
  test_eq_of_bound (ccc.collects Packing.bk) hχ i

theorem test_in_V (ccc : CCC P) (i : Mu) :
    existsIn (args P i) TestFormula.uniform (fun _ => ⊤) = Eval.ordinalTest P i :=
  test_in_V_of_bound (ccc.collects Packing.bk) i

end Compiled

end Continuum.SmallName
end
