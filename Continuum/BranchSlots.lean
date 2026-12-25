import Continuum.UpperSlots

/-! # The recursive tree certificate through all heights -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Tower Tower.Syntax StationaryName Iteration.Final
variable {n i : ℕ}

theorem positive_regular {i : ℕ} (l : 1 ≤ i) : RegularHeight (base i) := by
  cases i with
  | zero => omega
  | succ j => exact Tower.regular _

theorem cert_value (cl : AllPoints P) (cap : Collects (base m) P) (t i : ℕ) (l : 1 ≤ i) (e : i+t=m)
    {c : Cards C} (s : Levels c v) {T : Γ → Tab m} (Q : Tables.Named le_rfl C T)
    {j : Γ → Index m} {w : C.Term (fun γ => idx (j γ))} {J : Index m}
    (a : ∀ p, Computes w v (pointAt P J) p) :
    SmallName.cert (base m) v (Tower.Syntax.cert t i e c Q j w).formula =
      Tower.Eval.cert (tableTrace Q v) t i e J := by
  induction t generalizing Γ i J with
  | zero =>
    rw [Tower.Syntax.cert,Tower.Eval.cert]
    let d := c m le_rfl
    let R := Trees.Rep (le_refl (base m))
    let U := Trees.Named.fresh C (le_refl (base m))
    have reg := positive_regular (i := m) (by omega)
    apply some_tree (v := v) reg le_rfl d _ (s m le_rfl)
      (fun k x y => Tower.Eval.hit (tableTrace Q v) (predicate m (J,k,x,y)))
    intro A B
    rw [Context.Code.and,cert_and _ (Tower.inf m)]
    let V' := add (add v A.val) B.val
    have left := upper_slots (v := V') cl cap reg (d.extend R) (Q.extend R)
      (j := fun z => j z.1) (w := w.extend R) U (s m le_rfl) (J := J)
      (fun p => (a p).extend R A.val B.val)
    have right := branch_value (v := V') U (d.extend R) (s m le_rfl)
    exact congrArg₂ (· ⊓ ·) left right
  | succ t ih =>
    have h : i ≤ m := by omega
    have e' : i+1+t=m := by omega
    let L := coord h
    let R := Trees.Rep (mono h)
    let U := Trees.Named.fresh C (mono h)
    let d := c i h
    let G := C.extend R
    let D := Codec.domain (mono h) (d.extend R)
    let X := (G.last L).up L
    let Y := (G.bind L).last L
    let W := (G.bind L).bind L
    let c' := Cards.up (Cards.up (Cards.extend c R) L) L
    let Q' := ((Q.extend R).up L).up L
    let U' := (U.up L).up L
    rw [Tower.Syntax.cert,Tower.Eval.cert]
    apply some_tree (v := v) (positive_regular l) (mono h) d _ (s i h)
      (fun k x y b => Tower.Eval.cert (tableTrace Q v) t (i+1) e' (between h (J,k,x,y,b)))
    intro A B
    let V' := add (add v A.val) B.val
    rw [Context.Code.and,cert_and _ (Tower.inf m)]
    have right := branch_value (v := V') U (d.extend R) (s i h)
    refine congrArg₂ (fun x y : Value P => x ⊓ y) ?_ right
    unfold requested
    erw [three_all (C := G) (v := V')]
    apply iInf_congr
    intro k
    erw [twice cap D _ (mono h) (v := V') (s i h)]
    apply iInf_congr
    intro x
    apply iInf_congr
    intro y
    let V'' := add (add V' (pointAt P x)) (pointAt P y)
    have s' := (((s.extend R A.val B.val).up L (pointAt P x)).up L (pointAt P y))
    erw [by_bit (C := W) (v := V'')]
    erw [bit_value (v := V'') U' (c' i h) k _ _ X Y (s i h) (u := x) (w := y) rfl rfl]
    apply congrArg (reads _)
    funext b
    have f (p : P) := between_value (C := W) (c' m le_rfl) (j := fun z => j z.1.1.1) h
      (x := fun z => z.1.2) (y := Prod.snd) (s m le_rfl)
      ((((a p).extend R A.val B.val).up L (pointAt P x)).up L (pointAt P y)) k
      (at_point (C := W) (v := V'') h (fun z => z.1.2) X (j := x) rfl p)
      (at_point (C := W) (v := V'') h Prod.snd Y (j := y) rfl p) b
    exact ih (i+1) (by omega) e' s' Q'
      (j := fun z => between h (j z.1.1.1,k,z.1.2,z.2,b)) (J := between h (J,k,x,y,b)) f


end Continuum.FiniteHeight.Values
end
