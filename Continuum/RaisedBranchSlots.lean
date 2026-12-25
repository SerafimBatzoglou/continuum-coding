import Continuum.RaisedUpper

/-! # The nested branch certificate on all positive adjusted levels -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

def branchCert (W : Batch.Board (Batch.height (n+1)) P) :
    (t i : ℕ) → i+t=n → NodeAt (n+2) → Value P
  | 0, _, _, j => ask (i := n+1) fun k u v =>
    Batch.readValue W (Batch.predicate (n+1) (j,k,u,v))
  | t+1,i,e,j => ask (i := i+1) fun k u v b =>
    branchCert W t (i+1) (by omega) (Batch.between (show i ≤ n by omega) (j,k,u,v,b))

variable {C : Context (n+1) Γ} {v : C.Slot → Obj P}

theorem cert_value (cap : CollectsAt (width (n+1)) P) (t i : ℕ) (e : i+t=n)
    {c : Cards C} (s : Levels c v) {T : Γ → Tab (n+1)} (Q : Tables.Named le_rfl C T)
    {j : Γ → Index (n+1)} {w : C.Term (fun γ => idx (j γ))} {J : NodeAt (n+2)}
    (a : ∀ p, Computes w v (pointAt P J) p) :
    SmallName.cert (width (n+1)) v (Tower.Syntax.cert t (i+1) (by omega) c Q j w).formula =
      branchCert (tableTrace Q v) t i e J := by
  induction t generalizing Γ i J with
  | zero =>
    rw [Tower.Syntax.cert,branchCert]
    let d := c (n+1) le_rfl
    let R := Trees.Rep (le_refl (base (n+1)))
    let U := Trees.Named.fresh C (le_refl (base (n+1)))
    have reg := Batch.height_reg n
    apply some_tree (v := v) reg le_rfl le_rfl d _ (s (n+1) le_rfl)
      (fun k x y => Batch.readValue (tableTrace Q v) (Batch.predicate (n+1) (J,k,x,y)))
    intro A B
    rw [Context.Code.and,cert_and _ (infinite (n+1))]
    let V' := add (add v A.val) B.val
    have left := upper_slots (v := V') cap (d.extend R) (Q.extend R)
      (j := fun z => j z.1) (w := w.extend R) U (s (n+1) le_rfl) (J := J)
      (fun p => (a p).extend R A.val B.val)
    have right := branch_value (v := V') U (d.extend R) (s (n+1) le_rfl)
    exact congrArg₂ (· ⊓ ·) left right
  | succ t ih =>
    have g : i ≤ n := by omega
    let h := Nat.succ_le_succ g
    have e' : i+1+t=n := by omega
    let L := coord h
    let R := Trees.Rep (mono h)
    let U := Trees.Named.fresh C (mono h)
    let d := c (i+1) h
    let G := C.extend R
    let D := Codec.domain (mono h) (d.extend R)
    let X := (G.last L).up L
    let Y := (G.bind L).last L
    let W := (G.bind L).bind L
    let c' := Cards.up (Cards.up (Cards.extend c R) L) L
    let Q' := ((Q.extend R).up L).up L
    let U' := (U.up L).up L
    rw [Tower.Syntax.cert,branchCert]
    apply some_tree (v := v) (Batch.height_reg i) h (mono h) d _ (s (i+1) h)
      (fun k x y b => branchCert (tableTrace Q v) t (i+1) e' (Batch.between g (J,k,x,y,b)))
    intro A B
    let V' := add (add v A.val) B.val
    rw [Context.Code.and,cert_and _ (infinite (n+1))]
    have right := branch_value (v := V') U (d.extend R) (s (i+1) h)
    refine congrArg₂ (fun x y : Value P => x ⊓ y) ?_ right
    unfold requested
    erw [three_all (C := G) (v := V')]
    apply iInf_congr
    intro k
    erw [twice cap D _ (width_bound h) (v := V') (s (i+1) h)]
    apply iInf_congr
    intro x
    apply iInf_congr
    intro y
    let V'' := add (add V' (pointAt P x)) (pointAt P y)
    have s' := (((s.extend R A.val B.val).up L (pointAt P x)).up L (pointAt P y))
    erw [by_bit (C := W) (v := V'')]
    erw [bit_value (v := V'') U' (c' (i+1) h) k _ _ X Y (s (i+1) h) (u := x) (w := y) rfl rfl]
    apply congrArg (reads _)
    funext b
    have f (p : P) := between_value (C := W) (c' (n+1) le_rfl) (j := fun z => j z.1.1.1) g
      (x := fun z => z.1.2) (y := Prod.snd) (s (n+1) le_rfl)
      ((((a p).extend R A.val B.val).up L (pointAt P x)).up L (pointAt P y)) k
      (at_point (C := W) (v := V'') h (fun z => z.1.2) X (j := x) rfl p)
      (at_point (C := W) (v := V'') h Prod.snd Y (j := y) rfl p) b
    exact ih (i+1) e' s' Q'
      (j := fun z => between h (j z.1.1.1,k,z.1.2,z.2,b)) (J := Batch.between g (J,k,x,y,b)) f
end Continuum.FiniteHeight.Raised
end
