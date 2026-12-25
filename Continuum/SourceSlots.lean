import Continuum.SourceDecisions

/-! # Source labels, active points and the two kinds of adjacency -/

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
open BooleanTest Language.Source BooleanTest.Presented
variable {s : Γ → H} {i j k : Γ → ℕ} {n m l : ℕ}
    {T : C.Ref s} {o : C.Ref (fun _ => O)}
    {X : C.Term (fun γ => nat (i γ))} {Y : C.Term (fun γ => nat (j γ))}
    {Z : C.Term (fun γ => nat (k γ))}
variable {a' : Seq} (ho : v o.slot = ground P Ordinal.omega0)
    (hx : Computes X v (ground P n) p) (hy : Computes Y v (ground P m) p)
    (hz : Computes Z v (ground P l) p)
    (hn : (lit (word (v T.slot) (depth n)) (a' (depth n))).atCond p)
    (hm : (lit (word (v T.slot) (depth m)) (a' (depth m))).atCond p)
    (hl : (lit (word (v T.slot) (depth l)) (a' (depth l))).atCond p)

include ho hx hn in
theorem point_test : TestsAt v p (Source.pointCode o T X).formula (Point a' n) := by
  unfold Point Source.pointCode
  apply TestsAt.some_nat ho
  intro b
  have h : add v (ground P b) (some o.slot) = ground P Ordinal.omega0 := ho
  apply TestsAt.some_nat h
  intro d
  let env := add (add v (ground P b)) (ground P d)
  let u := (C.last nat).up nat
  let w := (C.bind nat).last nat
  let o' := (o.up nat).up nat
  have ih := (hx.up nat (ground P b)).up nat (ground P d)
  apply TestsAt.by_cases
  intro r k
  obtain ⟨q,l,z,bit⟩ := lit_cases (word (v T.slot) b) r
  have lq := l.trans k
  have len := length_value (v := env) (i := fun z => z.1.2) ((T.up nat).up nat) u
    (n := b) rfl bit
  have x := ref_value u (v := env) (small_nat P b) q
  have y := ref_value w (v := env) (small_nat P d) q
  have lt := y.lt_test len
  have eq := (x.place y o' ho).eq_test (ih.down lq)
  refine ⟨q,l,(lt.and eq).congr ?_⟩
  exact and_congr_left fun e => by rw [length_if (Value.down _ lq hn) bit e]

include ho hx hn in
theorem active_test : TestsAt v p (Source.active o T X).formula (Block.Active (serial a') n) := by
  rw [active_iff]
  exact (hx.eq_test (numeral_value _ 0 p)).or
    ((hx.eq_test (numeral_value _ 1 p)).or (point_test ho hx hn))

include ho hx hy in
theorem along_test : TestsAt v p (Source.along o X Y).formula (Along n m) := by
  unfold Along Source.along
  apply TestsAt.some_nat ho
  intro b
  let env := add v (ground P b)
  let r := o.up nat
  have x := ref_value (C.last nat) (v := env) (small_nat P b) p
  have z := numeral_value (C := C.bind nat) env 0 p
  have eq := (x.place z r ho).eq_test (hx.up nat (ground P b))
  have next := x.plus (numeral_value _ 1 p)
  exact eq.and ((next.place z r ho).eq_test (hy.up nat (ground P b)))

include ho hx hy hn in
theorem around_test : TestsAt v p (Source.around o T X Y).formula (Around a' n m) := by
  unfold Around Source.around
  apply TestsAt.some_nat ho
  intro b
  have h : add v (ground P b) (some o.slot) = ground P Ordinal.omega0 := ho
  apply TestsAt.some_nat h
  intro d
  let env := add (add v (ground P b)) (ground P d)
  let u := (C.last nat).up nat
  let w := (C.bind nat).last nat
  let o' := (o.up nat).up nat
  have ih := (hx.up nat (ground P b)).up nat (ground P d)
  have jh := (hy.up nat (ground P b)).up nat (ground P d)
  apply TestsAt.by_cases
  intro r k
  obtain ⟨q,l,z,bit⟩ := lit_cases (word (v T.slot) b) r
  have lq := l.trans k
  have len := length_value (v := env) (i := fun z => z.1.2) ((T.up nat).up nat) u
    (n := b) rfl bit
  have x := ref_value u (v := env) (small_nat P b) q
  have y := ref_value w (v := env) (small_nat P d) q
  have lt := y.lt_test len
  have eq := (x.place y o' ho).eq_test (ih.down lq)
  have next := y.plus (numeral_value _ 1 q)
  have after := (next.lt_test len).and ((x.place next o' ho).eq_test (jh.down lq))
  have wrap := (next.eq_test len).and
    ((x.place (numeral_value _ 0 q) o' ho).eq_test (jh.down lq))
  refine ⟨q,l,(lt.and (eq.and (after.or wrap))).congr ?_⟩
  constructor
  · rintro ⟨h,e,r⟩
    rw [← length_if (Value.down _ lq hn) bit e]
    exact ⟨h,e,r⟩
  · rintro ⟨h,e,r⟩
    rw [length_if (Value.down _ lq hn) bit e]
    exact ⟨h,e,r⟩

include ho hx hy hn hm in
theorem adj_test : TestsAt v p (Source.adjacent o T X Y).formula (Adj a' n m) :=
  (around_test ho hx hy hn).or ((around_test ho hy hx hm).or
    ((along_test ho hx hy).or (along_test ho hy hx)))

include ho hx hy hz hn hm hl in
theorem edge_test :
    TestsAt v p (Source.edge o T X Y Z).formula (Block.Edge (serial a') (pattern a') n m l) := by
  rw [edge_iff]
  have dist := (hx.ne_test hy).and ((hx.ne_test hz).and (hy.ne_test hz))
  have zero := numeral_value v 0 p
  have one := numeral_value v 1 p
  have a := (hx.eq_test one).and (adj_test ho hy hz hm hl)
  have b := (hy.eq_test one).and (adj_test ho hx hz hn hl)
  have c := (hz.eq_test one).and (adj_test ho hx hy hn hm)
  have hub := (hx.eq_test zero).or ((hy.eq_test zero).or
    ((hz.eq_test zero).or (a.or (b.or c))))
  exact (active_test ho hx hn).and ((active_test ho hy hm).and
    ((active_test ho hz hl).and (dist.and hub)))

omit [Nonempty P] in
theorem fix_bits (t : ℕ → Value P) (s : Finset ℕ) (p : P) :
    ∃ q ≤ p, ∃ a : Seq, ∀ i ∈ s, (lit (t i) (a i)).atCond q := by
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨p,le_rfl,fun _ => true,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u,l,a,h⟩ := ih p
    obtain ⟨q,k,b,e⟩ := lit_cases (t i) u
    refine ⟨q,k.trans l,Function.update a i b,?_⟩
    intro n m
    by_cases d : n = i
    · subst n; rw [Function.update_self]; exact e
    · rw [Function.update_of_ne d]
      exact Value.down _ k (h n ((Finset.mem_insert.mp m).resolve_left d))

theorem by_bits (t : ℕ → Value P) (s : Finset ℕ) (g : Seq → Prop)
    (v : α → Obj P) (φ : Existential α)
    (ok : ∀ p (a : Seq), (∀ i ∈ s, (lit (t i) (a i)).atCond p) → TestsAt v p φ (g a)) :
    val v φ = BooleanTest.evaluate t s g := by
  apply Value.ext
  intro p
  rw [BooleanTest.evaluate,some_at]
  constructor
  · intro h q l
    obtain ⟨r,d,a,m⟩ := fix_bits t s q
    exact ⟨r,d,⟨a,(ok r a m r le_rfl).mp (Value.down _ (d.trans l) h)⟩,
      (all_at ..).mpr fun i => m i.val i.property⟩
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,d,a,m⟩ := h q l
    exact ⟨r,d,(ok r a.val (fun i b => (all_at ..).mp m ⟨i,b⟩) r le_rfl).mpr a.property⟩

theorem active_value (o : C.Ref (fun _ => O)) (T : C.Ref s) (X : C.Term (fun γ => nat (i γ)))
    (v : C.Slot → Obj P) (ho : v o.slot = ground P Ordinal.omega0)
    (n : ℕ) (hx : ∀ p, Computes X v (ground P n) p) :
    val v (Source.active o T X).formula = BooleanTest.Eval.active (word (v T.slot)) n := by
  unfold Eval.active
  apply by_bits
  intro p a m
  exact active_test (T := T) (a' := a) ho (hx p) (m _ (by simp))

theorem edge_value (o : C.Ref (fun _ => O)) (T : C.Ref s) (X : C.Term (fun γ => nat (i γ)))
    (Y : C.Term (fun γ => nat (j γ))) (Z : C.Term (fun γ => nat (k γ)))
    (v : C.Slot → Obj P) (ho : v o.slot = ground P Ordinal.omega0)
    (n m l : ℕ) (hx : ∀ p, Computes X v (ground P n) p)
    (hy : ∀ p, Computes Y v (ground P m) p) (hz : ∀ p, Computes Z v (ground P l) p) :
    val v (Source.edge o T X Y Z).formula = BooleanTest.Eval.edge (word (v T.slot)) n m l := by
  unfold Eval.edge
  apply by_bits
  intro p a e
  exact edge_test (T := T) (a' := a) ho (hx p) (hy p) (hz p)
    (e _ (by simp)) (e _ (by simp)) (e _ (by simp))

end Compiled

end Continuum.SmallName
end
