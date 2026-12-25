import Continuum.PointedFailure

/-! # Descending paths with arbitrary Boolean-valued choices -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)
open Pointed (origin pairs)
open Template.Boolean (rowCert powerDomain topSet smallDomain)
variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}


def pathAt (m : ℕ) (f : Obj P) (n : ℕ) (i : Points m) :=
  bSet.pair (ground P n) (pointAt P i) ∈ᴮ f

def downSequence (R : α → α → Value P) (g : ℕ → α → Value P) :=
  (⨅ n, ⨆ i, g n i) ⊓ (⨅ n, ⨅ i, ⨅ j, (g n i)ᶜ ⊔ ((g (n+1) j)ᶜ ⊔ R j i))

theorem next_use (i : C.Ref a) (n : ℕ) (e : v i.slot = ground P n)
    (h : ∀ γ z, mem z (b γ) ↔ z = a γ ∨ mem z (a γ))
    {l : Γ → Prop} (u : (C.given b).Code l) :
    cert (base m) v ((i.term.successor h).use u).formula =
      cert (base m) (add v (ground P (↑(n+1 : ℕ)))) u.formula := by
  apply Value.ext
  intro p
  have t : Computes i.term v (ground P n) p := by
    rw [← e]
    exact ref_value i (e.symm ▸ small_nat P n) p
  have j : ((n+1 : ℕ) : Ordinal.{0}) = Order.succ (n : Ordinal.{0}) := by
    rw [Nat.cast_add_one,Order.succ_eq_add_one]
  rw [j]
  exact (t.successor (by rw [← j]; exact cardNat _) h).use u

theorem path_value (cap : Collects (base m) P) (k : C.Ref (fun _ => top m))
    (o : C.Ref (fun _ => zeroHeight m)) (r : C.Ref a) (f : C.Ref b)
    (hk : v k.slot = topSet P m) (ho : v o.slot = ground P Ordinal.omega0) :
    cert (base m) v (Pointed.pathCode k o r f).formula =
      downSequence (relation m (v r.slot)) (pathAt m (v f.slot)) := by
  simp only [Pointed.pathCode,Context.Code.and,cert_and _ (Tower.inf _),Context.Domain.each]
  refine congrArg₂ (· ⊓ ·) ?_ ?_
  · simp only [Context.Bounded.code,cert_fromBounded _ (Tower.inf m),
      Context.Domain.all,Context.Domain.ex]
    erw [Compiled.ball (Compiled.naturals P) v _ _ ho]
    apply iInf_congr
    intro n
    erw [bex_top _ (show add v (ground P n) (some k.slot) = topSet P m from hk)]
    apply iSup_congr
    intro i
    erw [Context.Ref.link,truth_link]
    rfl
  · erw [each_nat cap _ ho]
    apply iInf_congr
    intro n
    let w := add v (ground P n)
    erw [next_use (C.last nat) n (v := w) rfl]
    simp only [Context.Bounded.code,cert_fromBounded _ (Tower.inf m),Context.Domain.all]
    let u := add w (ground P (↑(n+1 : ℕ)))
    erw [ball_top _ (show u (some (some k.slot)) = topSet P m from hk)]
    apply iInf_congr
    intro i
    erw [ball_top _ (show add u (pointAt P i) (some (some (some k.slot))) = topSet P m from hk)]
    apply iInf_congr
    intro j
    simp only [Context.Bounded.imp,truth_imp,Context.Ref.link,truth_link]
    rfl



theorem path_onto (g : ℕ → Points m → Value P) :
    ∃ f : Candidates (base m) P, pathAt m f.val = g := by
  let D := (Coordinates.nat P).prod (Tower.Full.points P m)
  have sz : #(ℕ × Points m) ≤ base m := by
    simp only [mk_prod,Cardinal.mk_nat,mk_ord_toType,lift_id]
    exact (mul_le_mul' (Tower.inf m) (le_refl (base m))).trans (mul_eq_self (Tower.inf m)).le
  have sm : ∀ j, Packed (base m) (D.point j) :=
    fun j => Packed.pair (Tower.inf m) (small_nat P j.1) (packed_point le_rfl j.2)
  refine ⟨⟨_,D.packed_write (Tower.inf m) sz sm (Function.uncurry g)⟩,?_⟩
  funext x y
  exact congrFun (D.trace_write (Function.uncurry g)) (x,y)

def defect (R : α → α → Value P) :=
  extFailure R ⊔ ⨆ g, downSequence R g

theorem bad_value (cap : Collects (base m) P) (k : C.Ref (fun _ => top m))
    (r : C.Ref a) (hk : v k.slot = topSet P m) :
    cert (base m) v (Pointed.badCode k r).formula = defect (relation m (v r.slot)) := by
  simp only [Pointed.badCode,Context.Code.or,Context.Code.congr,cert_or]
  refine congrArg₂ (· ⊔ ·) ?_ ?_
  · rw [Context.Bounded.code,cert_fromBounded _ (Tower.inf _),ext_value k r hk]
  · let H := fun f : Candidates (base m) P => pathAt m f.val
    have surj : Function.Surjective H := path_onto
    rw [← surj.iSup_comp]
    apply Value.ext
    intro p
    rw [(pointed_omega cap v p).use,Context.any,cert_ex _ (Tower.inf _)]
    suffices (⨆ f : Candidates (base m) P, cert (base m) (add (add v (ground P Ordinal.omega0)) f.val)
        (Pointed.pathCode ((k.keep (fun _ => zeroHeight m)).up id)
          ((C.known (fun _ => zeroHeight m)).up id) ((r.keep (fun _ => zeroHeight m)).up id)
          ((C.given (fun _ => zeroHeight m)).last id)).formula) =
            ⨆ f, downSequence (relation m (v r.slot)) (H f) by rw [this]
    apply iSup_congr
    intro f
    exact path_value cap _ _ _ _ hk rfl

end Continuum.FiniteHeight.Values
end
