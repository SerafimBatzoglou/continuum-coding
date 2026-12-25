import Continuum.RaisedKey
import Continuum.RaisedSums

/-! # Local triples, shifts and global addresses at the adjusted levels -/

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
open Tower Tower.Syntax Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}

abbrev NodeAt (j : ℕ) := Continuum.Index (Batch.height j)

theorem width_bound (h : i ≤ m) : Batch.height i ≤ width m :=
  (height_le i).trans (Batch.increasing.monotone h)

theorem address_bound (h : i ≤ m) : Batch.height (i+1) ≤ Order.succ (width m) :=
  Order.succ_le_succ (Batch.increasing.monotone h)

theorem shift (h : i ≤ m) (k : i+1 ≤ m+1) (c : C.Ref (fun _ => carrier h))
    {f : Γ → Points (i+1)} {u : C.Term (fun γ => Tuple.val (mono k) (f γ))}
    {j : NodeAt (i+1)} (hc : v c.slot = ground P (Batch.height i).ord)
    (a : Computes u v (pointAt P j) p) :
    Computes (Tagged.shift (mono h) (mono k) (Tower.inf i) (FiniteHeight.succ i).symm c f u)
      v (pointAt P (Batch.shift i j).val) p := by
  have ac := (card_ord _).le.trans (width_bound h)
  have bc := size_rank (address_bound h) j
  have z : Packed (width m) (v c.slot) := by
    rw [hc]; exact Packed.ground_packed (infinite m) _ ac
  have l := ref_value c z p
  rw [hc] at l
  rw [at_rank] at a
  rw [at_rank,Batch.shift_rank]
  unfold Tagged.shift
  apply Computes.congr
  exact Computes.addOrd ac bc l a

theorem triple_value (h : i+1 ≤ m+1) {x y : Γ → Points (i+1)}
    {u : C.Term (fun γ => Tuple.val (mono h) (x γ))}
    {w : C.Term (fun γ => Tuple.val (mono h) (y γ))}
    {j k : NodeAt (i+1)} (a : Computes u v (pointAt P j) p)
    (b : Computes w v (pointAt P k) p) (d : Bool) :
    Computes (tripleCode h x y u w d) v (pointAt P (Batch.triple i (j,k,d))) p := by
  have big := (Batch.height_reg i).unct.le
  have t := single (C := C) (g := fun _ => Packing.bit (Tower.inf (i+1)) d)
    (mono h) (Tower.inf (i+1)) (address_bound (Nat.le_of_succ_le_succ h)) big
    (number_value (C := C) h big v d.toNat p)
  exact ((t.cons (g := y) b).cons (g := x) a).rank

theorem cell_value (h : i+1 ≤ m) (c : C.Ref (fun _ => carrier (Nat.le_of_succ_le h)))
    {x y : Γ → Points (i+1)} {u : C.Term (fun γ => coord h (x γ))}
    {w : C.Term (fun γ => coord h (y γ))}
    {j k : NodeAt (i+1)} (hc : v c.slot = ground P (Batch.height i).ord)
    (a : Computes u v (pointAt P j) p) (b : Computes w v (pointAt P k) p) (d : Bool) :
    Computes (cellCode h c x y u w d) v (pointAt P (Batch.cell i (j,k,d)).val) p :=
  shift (Nat.le_of_succ_le h) (h.trans (Nat.le_succ _)) c hc (triple_value (x := x) (y := y) (h.trans (Nat.le_succ _)) a b d)

theorem lift_value (h : i ≤ m) {x : Γ → Points i}
    {u : C.Term (fun γ => coord h (x γ))} {j : NodeAt i}
    (a : Computes u v (pointAt P j) p) :
    Computes (Tower.Syntax.lift h x u) v
      (pointAt P (Packing.lift (Batch.height_strict.monotone (h.trans (Nat.le_succ _))) j)) p := by
  rw [Values.point_lift]
  exact a.congr _

variable (c : C.Ref (fun _ => top m)) {j : Γ → Index m} {w : C.Term (fun γ => idx (j γ))}
    {J : NodeAt (m+1)}

theorem global_value (hc : v c.slot = ground P (Batch.height m).ord)
    (a : Computes w v (pointAt P J) p) :
    Computes (globalCode c j w) v (pointAt P (Batch.shift m J).val) p :=
  (shift le_rfl le_rfl c (f := j) hc a).congr _

theorem upper_value {x y : Γ → Points m} {u : C.Term (fun γ => point (x γ))}
    {r : C.Term (fun γ => point (y γ))} {X Y : NodeAt m}
    (hc : v c.slot = ground P (Batch.height m).ord) (a : Computes w v (pointAt P J) p)
    (k : Fin 3) (b : Computes u v (pointAt P X) p) (e : Computes r v (pointAt P Y) p) :
    Computes (upperCode c j w k x y u r) v (pointAt P (Batch.predicate m (J,k,X,Y)).val) p := by
  let f := Packing.lift (Tower.next m)
  have big := (Batch.height_reg m).unct.le
  have t := single (C := C) (g := fun γ => f (y γ)) le_rfl (Tower.inf (m+1))
    (address_bound le_rfl) big (lift_value (x := y) le_rfl e)
  have z := t.cons (g := fun γ => f (x γ)) (lift_value (x := x) le_rfl b)
  have a' := z.cons (g := fun _ => Packing.three (Tower.inf (m+1)) k)
    (number_value (C := C) le_rfl big v k.val p)
  exact shift le_rfl le_rfl c hc (a'.cons (g := j) a).rank



section
variable {C : Context (m+1) Γ} (c : C.Ref (fun _ => top (m+1)))
    {j : Γ → Index (m+1)} {w : C.Term (fun γ => idx (j γ))}
    {J : NodeAt (m+2)} {v : C.Slot → Obj P}

theorem between_value (h : i ≤ m) {x y : Γ → Points (i+1)}
    {u : C.Term (fun γ => coord (Nat.succ_le_succ h) (x γ))}
    {r : C.Term (fun γ => coord (Nat.succ_le_succ h) (y γ))}
    {X Y : NodeAt (i+1)} (hc : v c.slot = ground P (Batch.height (m+1)).ord)
    (a : Computes w v (pointAt P J) p) (k : Fin 3)
    (b : Computes u v (pointAt P X) p) (e : Computes r v (pointAt P Y) p) (d : Bool) :
    Computes (betweenCode (Nat.succ_le_succ h) c j w k x y u r d) v
      (pointAt P (Batch.between h (J,k,X,Y,d))) p := by
  let l := Nat.succ_le_succ h
  let f := Packing.lift ((mono l).trans (Tower.next (m+1)))
  have big := (Batch.height_reg (m+1)).unct.le
  have t := single (C := C) (g := fun _ => Packing.bit (Tower.inf (m+2)) d)
    le_rfl (Tower.inf (m+2)) (address_bound le_rfl) big
    (number_value (C := C) le_rfl big v d.toNat p)
  have z := (t.cons (g := fun γ => f (y γ)) (lift_value (x := y) l e)).cons
    (g := fun γ => f (x γ)) (lift_value (x := x) l b)
  have a' := z.cons (g := fun _ => Packing.three (Tower.inf (m+2)) k)
    (number_value (C := C) le_rfl big v k.val p)
  exact global_value c hc (a'.cons (g := j) a).rank

theorem bottom_value {η : Γ → Option (Points (m+1))}
    {z : C.Term (fun γ => idx (position (m+1) (η γ)))} {k : Option (NodeAt (m+1))}
    (hc : v c.slot = ground P (Batch.height (m+1)).ord) (a : Computes w v (pointAt P J) p)
    (b : Computes z v (pointAt P (Batch.position m k)) p) (d : Bool) :
    Computes (bottomCode c j w η z d) v (pointAt P (Batch.bottom m (J,k,d))) p :=
  global_value c hc
    (triple_value (x := j) (y := fun γ => position (m+1) (η γ)) le_rfl a b d)

end

end Continuum.FiniteHeight.Raised
end
