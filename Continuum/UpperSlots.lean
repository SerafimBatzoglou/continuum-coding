import Continuum.TreeRequests

/-! # The top tree is tested by all of its local table addresses -/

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

theorem upper_slots (cl : AllPoints P) (cap : Collects (base m) P) (reg : RegularHeight (base m))
    (d : C.Ref (fun _ => top m)) {T : Γ → Tab m} (t : Tables.Named le_rfl C T)
    {j : Γ → Index m} {w : C.Term (fun γ => idx (j γ))} {U : Γ → Tower.Tree m}
    (u : Trees.Named le_rfl C U) (hd : v d.slot = ground P (base m).ord)
    {J : Index m} (a : ∀ p, Computes w v (pointAt P J) p) :
    SmallName.cert (base m) v (Tower.Syntax.upper d t j w u).formula =
      requested (treeTrace u v) (fun k x y => Tower.Eval.hit (tableTrace t v)
        (predicate m (J,k,x,y))) := by
  let D := Codec.domain le_rfl d
  let X := (C.last point).up point
  let Y := (C.bind point).last point
  let W := (C.bind point).bind point
  let u' := (u.up point).up point
  let t' := (t.up point).up point
  let d' := (d.up point).up point
  unfold Tower.Syntax.upper requested
  erw [three_all (C := C) (v := v)]
  apply iInf_congr
  intro k
  erw [twice cap D _ le_rfl (v := v) hd]
  apply iInf_congr
  intro x
  apply iInf_congr
  intro y
  let V' := add (add v (pointAt P x)) (pointAt P y)
  have b (p : P) := upper_value (C := W) d' (j := fun z => j z.1.1)
    (x := fun z => z.1.2) (y := Prod.snd) hd
    (((a p).up point (pointAt P x)).up point (pointAt P y)) k
    (at_point (C := W) (v := V') le_rfl (fun z => z.1.2) X (j := x) rfl p)
    (at_point (C := W) (v := V') le_rfl Prod.snd Y (j := y) rfl p)
  have r := read_value (C := W) cl cap reg t' d'
    (fun z => predicate m (j z.1.1,k,z.1.2,z.2)) _
    (fun z => (U z.1.1).bit k z.1.2 z.2) (u'.bit d' k (fun z => z.1.2) Prod.snd X Y)
    (v := V') hd (j := predicate m (J,k,x,y)) b
  rw [bit_value (v := V') u' d' k _ _ X Y hd (u := x) (w := y) rfl rfl] at r
  exact r

end Continuum.FiniteHeight.Values
end
