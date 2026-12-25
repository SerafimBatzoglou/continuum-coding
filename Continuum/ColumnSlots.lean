import Continuum.HighValues

/-! # The simultaneous column test and its negation in the Boolean model -/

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
variable {s : Γ → H} {i : Γ → ℕ} {u w y' : Γ → Kappa}
    (o : C.Ref (fun _ => O)) (S : C.Ref s) (U : C.Ref (fun γ => k (u γ)))
    (V : C.Ref (fun γ => k (w γ))) (W : C.Ref (fun γ => k (y' γ)))
    (I : C.Ref (fun γ => nat (i γ))) (v : C.Slot → Obj P)

def Dual {g : Γ → Prop} (f : C.Both g) (v : C.Slot → Obj P) (x : Value P) :=
  val v f.yes.formula = x ∧ val v f.no.formula = xᶜ

theorem Dual.of_signs {g : Γ → Prop} {f : C.Both g} {v : C.Slot → Obj P} {x : Value P}
    (h : ∀ p, Signs f v x p) : Dual f v x :=
  ⟨Value.ext fun p => (h p).1, Value.ext fun p => (h p).2⟩

theorem Dual.signs {g : Γ → Prop} {f : C.Both g} {v : C.Slot → Obj P} {x : Value P}
    (h : Dual f v x) (p : P) : Signs f v x p := by rw [Signs,h.1,h.2]; exact ⟨Iff.rfl,Iff.rfl⟩

theorem Dual.and {g j : Γ → Prop} {f : C.Both g} {b : C.Both j}
    {v : C.Slot → Obj P} {x y : Value P} (a : Dual f v x) (h : Dual b v y) :
    Dual (f.and b) v (x ⊓ y) := by
  unfold Dual val at *
  simp only [Context.Both.and,Context.Code.and,Context.Code.congr,Context.Code.or,
    cert_and _ Packing.bk,cert_or,a.1,a.2,h.1,h.2,compl_inf,and_self]

theorem Dual.quant {g : Γ × ℕ → Prop} (d : C.Domain nat)
    {f : (C.bind nat).Both g} {v : C.Slot → Obj P} {x : ℕ → Value P}
    (cap : Collects (ℵ_ 2) P) (o : v d.ref.slot = ground P Ordinal.omega0)
    (h : ∀ i : ℕ, Dual f (add v (ground P i)) (x i)) :
    Dual (d.every f) v (⨅ i, x i) ∧ Dual (d.someOne f) v (⨆ i, x i) := by
  have all (φ : Existential (Option C.Slot)) :
      val v (.all d.ref.slot φ) = ⨅ i : ℕ, val (add v (ground P i)) φ :=
    each (naturals P) v _ cap φ o
  have ex (φ : Existential (Option C.Slot)) :
      val v (.ex ((Existential.fromBounded (.mem none (some d.ref.slot))).and φ)) =
        ⨆ i : ℕ, val (add v (ground P i)) φ :=
    someOf (naturals P) v _ φ o
  have yes i := (h i).1
  have no i := (h i).2
  constructor
  · constructor
    · exact (all _).trans (iInf_congr yes)
    · exact (ex _).trans ((iSup_congr no).trans compl_iInf.symm)
  · constructor
    · exact (ex _).trans (iSup_congr yes)
    · exact (all _).trans ((iInf_congr no).trans compl_iSup.symm)

omit [Nonempty P] in
theorem cuts_eq (x y z : Real P) (i : ℕ) :
    (⨅ a : ℕ, ⨆ b : ℕ, Value.const P (a < b) ⊓
      (x i b ⊓ (y i b ⊓ z i b))) = columns x y z i := by
  apply Value.ext
  intro p
  simp only [columns,all_at,some_at,inf_at,Value.const]
  constructor
  · intro h a q l
    obtain ⟨u,k,b,j,r⟩ := h a q l
    exact ⟨u,k,⟨b,j.le⟩,r⟩
  · intro h a q l
    obtain ⟨u,k,b,r⟩ := h (a+1) q l
    exact ⟨u,k,b.val,b.property,r⟩

theorem simultaneous (cap : Collects (ℵ_ 2) P) (ho : v o.slot = ground P Ordinal.omega0)
    (a b e : Kappa) (n : ℕ) (hu : v U.slot = vtx a) (hv : v V.slot = vtx b)
    (hw : v W.slot = vtx e) (hi : v I.slot = ground P n) :
    Dual (Data.simultaneous (u := u) (v := w) (w := y') o S U V W i I) v
      (columns (reals (v S.slot) a) (reals (v S.slot) b) (reals (v S.slot) e) n) := by
  let d := Codec.naturals o
  let l := (C.last nat).up nat
  let j := (C.bind nat).last nat
  let z := ((I.up nat).up nat).term.pair j.term
  let m := (S.up nat).up nat
  let test := (l.term.natLt j.term).and ((((U.up nat).up nat).term.link z m).and
    ((((V.up nat).up nat).term.link z m).and (((W.up nat).up nat).term.link z m)))
  let r := reals (v S.slot)
  let goal (k h : ℕ) := Value.const P (k < h) ⊓ (r a n h ⊓ (r b n h ⊓ r e n h))
  have facts (k h : ℕ) : Dual test (add (add v (ground P k)) (ground P h)) (goal k h) := by
    let w := add (add v (ground P k)) (ground P h)
    have left (p : P) : Computes l.term w (ground P k) p := ref_value l (v := w) (small_nat P k) p
    have right (p : P) : Computes j.term w (ground P h) p := ref_value j (v := w) (small_nat P h) p
    have ix (p : P) : Computes ((I.up nat).up nat).term w (ground P n) p := by
      rw [← hi]
      exact ref_value ((I.up nat).up nat) (v := w) (show Packed (ℵ_ 2) (v I.slot) by rw [hi]; exact small_nat P n) p
    have value {f : Γ → H} (A : C.Ref f) (i : Kappa) (eq : v A.slot = vtx i) :
        Dual (((A.up nat).up nat).term.link z m) w (r i n h) := by
      apply Dual.of_signs
      intro p
      have u : Computes ((A.up nat).up nat).term w (vtx i) p := by
        rw [← eq]
        exact ref_value ((A.up nat).up nat) (v := w) (show Packed (ℵ_ 2) (v A.slot) by
          rw [eq]; exact (Slots.large P).2 i) p
      exact u.link ((ix p).pair (right p)) m
    exact (Dual.of_signs (fun p => (left p).natLt (right p))).and
      ((value U a hu).and ((value V b hv).and (value W e hw)))
  have some (k : ℕ) := (Dual.quant (d.up nat) cap (show add v (ground P k) (some d.ref.slot) = _
    from ho) (facts k)).2
  rw [← cuts_eq]
  exact (Dual.quant d cap ho some).1

theorem read_value {g : Γ → H} (R : C.Ref g) (cap : Collects (ℵ_ 2) P)
    (ho : v o.slot = ground P Ordinal.omega0)
    (a b e : Kappa) (hu : v U.slot = vtx a) (hv : v V.slot = vtx b)
    (hw : v W.slot = vtx e) :
    val v (Data.read o S u w y' U V W R).formula =
      ⨅ n, agree (word (v R.slot) n)
        (columns (reals (v S.slot) a) (reals (v S.slot) b) (reals (v S.slot) e) n) := by
  let f := Data.simultaneous (u := fun z => u z.1) (v := fun z => w z.1) (w := fun z => y' z.1)
    (o.up nat) (S.up nat) (U.up nat) (V.up nat) (W.up nat) Prod.snd (C.last nat)
  let yes := (C.last nat).inside (R.up nat)
  change cert _ v (.all o.slot (yes.both.iff f).yes.formula) = _
  rw [each (naturals P) _ _ cap _ ho]
  apply iInf_congr
  intro n
  have h := simultaneous (u := fun z => u z.1) (w := fun z => w z.1) (y' := fun z => y' z.1)
    (i := Prod.snd) (o.up nat) (S.up nat) (U.up nat) (V.up nat) (W.up nat)
    (C.last nat) (add v (ground P n)) cap ho a b e n hu hv hw rfl
  exact signs_iff (bounded_signs yes _) h.signs

omit [Nonempty P] in
theorem codes_change {x y : ℕ → Value P} {i : Mu}
    (h : (⨅ n, agree (x n) (y n)).atCond p) (d : q ≤ p) (t : CodesAt x i q) :
    CodesAt y i q := by
  obtain ⟨f,a,b,c,e⟩ := t
  exact ⟨f,a,b,fun m z l =>
    ((agree_at ..).mp ((all_at ..).mp h _) z (l.trans d)).symm.trans (c m z l),
    fun m n z l => ((agree_at ..).mp ((all_at ..).mp h _) z
      (l.trans d)).symm.trans (e m n z l)⟩

theorem above_change {x y : ℕ → Value P} {i : Mu}
    (h : (⨅ n, agree (x n) (y n)).atCond p) (t : (Full.above x i).atCond p) :
    (Full.above y i).atCond p := by
  rw [Full.high_iff] at t ⊢
  intro q l
  obtain ⟨z,k,j,r,m⟩ := t q l
  exact ⟨z,k,j,r,codes_change h (k.trans l) m⟩

theorem notLow_value (M' : C.Ref (fun _ => M)) {δ : Γ → Mu}
    (D : C.Ref (fun γ => m (δ γ))) (cap : Collects (ℵ_ 2) P)
    (ho : v o.slot = ground P Ordinal.omega0) (hm : v M'.slot = ground P (ℵ₁ : Cardinal.{0}).ord)
    (i : Mu) (hd : v D.slot = below P _ i)
    (a b e : Kappa) (hu : v U.slot = vtx a) (hv : v V.slot = vtx b)
    (hw : v W.slot = vtx e) :
    val v (Data.notLow M' o S δ D u w y' U V W).formula =
      (edges (reals (v S.slot)) i a b e)ᶜ := by
  let r := C.last id
  let x := reals (v S.slot)
  let t := columns (x a) (x b) (x e)
  let check := Data.read (o.up id) (S.up id) (fun z => u z.1) (fun z => w z.1)
    (fun z => y' z.1) (U.up id) (V.up id) (W.up id) r
  let test := High.notLow (M'.up id) (o.up id) r (fun z => δ z.1) (D.up id)
  have eq (z : Bag P) : cert (ℵ_ 2) (add v z.val) (check.and test).formula =
      (⨅ n, agree (word z.val n) (t n)) ⊓ Full.above (word z.val) i := by
    change cert _ _ (check.formula.and test.formula) = _
    rw [cert_and _ Packing.bk]
    apply congrArg₂ (· ⊓ ·)
    · have g := read_value (C := C.bind id) (u := fun z => u z.1) (w := fun z => w z.1) (y' := fun z => y' z.1)
        (o.up id) (S.up id) (U.up id) (V.up id) (W.up id) (add v z.val) r cap ho a b e hu hv hw
      exact g
    · have g := high_value (C := C.bind id) r (o.up id) (add v z.val) i (M'.up id) (δ := fun z => δ z.1) (D.up id)
        cap hm hd ho z.property
      exact g
  change cert _ _ (.ex (check.and test).formula) = (low t i)ᶜ
  rw [cert_ex _ Packing.bk,low,compl_compl,← Full.high_iff]
  simp only [eq]
  refine le_antisymm (iSup_le fun _ p h => above_change h.1 h.2) ?_
  obtain ⟨z,g⟩ := words t
  apply le_iSup_of_le z
  rw [g]
  exact fun p h => ⟨(all_at ..).mpr fun _ => (agree_at ..).mpr fun _ _ => Iff.rfl,h⟩

end Compiled

end Continuum.SmallName
end
