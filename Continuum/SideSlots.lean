import Continuum.BranchSlots

/-! # All subset decisions and the additional stationarity bit -/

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

variable {C : Context (n+1) Γ} {v : C.Slot → Obj P}
    {c : Cards C} {T : Γ → Tab (n+1)} {j : Γ → Index (n+1)}
    {w : C.Term (fun γ => idx (j γ))} {J : Index (n+1)}
    {d : Γ → Bool} {a : Γ → V (n+1)}

theorem oneSide_value (cl : AllPoints P) (cap : Collects (base (n+1)) P) (s : Levels c v)
    (Q : Tables.Named le_rfl C T) (a : ∀ p, Computes w v (pointAt P J) p)
    (η : Γ → Option (Points (n+1))) {z : C.Term (fun γ => idx (position (n+1) (η γ)))}
    {k : Option (Points (n+1))} (b : ∀ p, Computes z v (pointAt P (position (n+1) k)) p)
    (test : C.Bounded (fun γ => d γ = true)) :
    SmallName.cert (base (n+1)) v (oneSide c Q j w η z d test).formula =
      reads (truth test.formula v) fun r => Tower.Eval.cert (tableTrace Q v) n 1 (Nat.add_comm ..)
        (bottom (n+1) (J,k,r)) := by
  unfold oneSide
  erw [by_bit (C := C) (v := v)]
  apply congrArg (reads _)
  funext r
  exact cert_value cl cap n 1 le_rfl (Nat.add_comm ..) s Q
    (j := fun γ => bottom (n+1) (j γ,η γ,r)) (J := bottom (n+1) (J,k,r))
    (fun p => bottom_value (c _ le_rfl) (j := j) (η := η) (k := k)
      (s _ le_rfl) (a p) (b p) r)

theorem at_last (s : Levels c v) (p : P) :
    Computes ((c _ le_rfl).term.congr (b := fun _ => idx (position (n+1) none))
      fun _ => Subtype.ext (congrArg Ordinal.toZFSet (Tower.last_eq _).symm))
      v (pointAt P (position (n+1) none)) p := by
  have sm : Packed (base (n+1)) (v (c _ le_rfl).slot) := by
    rw [s _ le_rfl]
    exact Packed.ground_packed (Tower.inf _) _ (card_ord _).le
  have u := ref_value (v := v) (c _ le_rfl) sm p
  rw [s _ le_rfl] at u
  change Computes _ v (pointAt P (Tower.last (n+1))) p
  rw [at_rank]
  rw [← Tower.last_eq] at u
  exact u.congr _

omit [Nonempty P] in
theorem optional_inf (f : Option α → Value P) :
    (⨅ j, f j) = (⨅ i, f (some i)) ⊓ f none := by
  apply Value.ext
  intro p
  simp only [all_at,inf_at]
  exact ⟨fun h => ⟨fun i => h _, h _⟩, fun h z => by cases z with
    | none => exact h.2
    | some i => exact h.1 i⟩



set_option maxHeartbeats 400000 in
theorem sides_value (cl : AllPoints P) (cap : Collects (base (n+1)) P) (s : Levels c v)
    (Q : Tables.Named le_rfl C T) (f : ∀ p, Computes w v (pointAt P J) p)
    (X : C.Ref a) (test : C.Bounded (fun γ => d γ = true)) :
    SmallName.cert (base (n+1)) v (Tower.Syntax.sides c Q j w X d test).formula =
      Tower.Eval.sides (tableTrace Q v) J ((Tower.Full.points P (n+1)).trace (v X.slot))
        (truth test.formula v) := by
  let k := c (n+1) le_rfl
  let i := C.last point
  let u := fun z : Γ × Points (n+1) => digit (view (a z.1)) z.2
  let t := (i.inside (X.up point)).congr fun z => (digit_iff (view (a z.1)) z.2).symm
  have b := oneSide_value cl cap s Q (j := j) f (fun _ => none)
    (k := none) (at_last s) (d := d) test
  rw [Tower.Syntax.sides,Context.Code.congr,Context.Code.and,
    cert_and _ (Tower.inf (n+1)),Tower.Eval.sides,optional_inf]
  refine congrArg₂ (fun x y : Value P => x ⊓ y) ?_ b
  erw [each cap (Codec.domain le_rfl k) _ le_rfl (v := v) (s _ le_rfl)]
  apply iInf_congr
  intro l
  let V' := add v (pointAt P l)
  have ht (p : P) := lift_value (x := Prod.snd) le_rfl
    (at_point (C := C.bind point) (v := V') le_rfl Prod.snd i (j := l) rfl p)
  have g := oneSide_value cl cap (s.up point (pointAt P l)) (Q.up point)
    (j := fun z => j z.1) (J := J) (w := w.up point) (fun p => (f p).up point (pointAt P l))
    (fun z => some z.2) (z := Tower.Syntax.lift le_rfl Prod.snd i.term)
    (k := some l) ht (d := u) t
  exact g


end Continuum.FiniteHeight.Values
end
