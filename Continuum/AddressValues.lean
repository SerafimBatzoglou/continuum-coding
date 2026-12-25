import Continuum.TupleValues

/-! # Ordinal shifts and the decoder's local table addresses -/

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

open Ordinal
theorem sum_type {u w : Ordinal.{0}} (l : u.card ≤ base m) (j : w.card ≤ base m)
    (k : (u+w).card ≤ base m) :
    Tagged.order.TypeOf (Tagged.sum (Segment.standard u l) (Segment.standard w j)).bound
      (ord (u+w) k) := by
  apply (Tagged.order.typeOf_ord _
    (Sum.Lex (LT.lt : u.ToType → _ → Prop) (LT.lt : w.ToType → _ → Prop))
    (Tagged.comparison (s := l) (t := j)) _ _).mpr
  rw [type_sum_lex]
  change typeLT u.ToType + typeLT w.ToType = _
  rw [type_toType,type_toType]

variable {o w : Γ → Ordinal.{0}} {s : ∀ γ, (o γ).card ≤ base m}
    {j : ∀ γ, (w γ).card ≤ base m} {S : C.Term (fun γ => ord (o γ) (s γ))}
    {T : C.Term (fun γ => ord (w γ) (j γ))} {j₀ n : Ordinal.{0}}

theorem Computes.addOrd {k : ∀ γ, (o γ + w γ).card ≤ base m}
    (l : j₀.card ≤ base m) (r : n.card ≤ base m) (sz : (j₀+n).card ≤ base m)
    (h : Computes S v (ground P j₀) p) (g : Computes T v (ground P n) p) :
    Computes (Tagged.add o w (s := s) (t := j) (u := k) S T) v (ground P (j₀+n)) p := by
  have a := h.replace (liftV_packed _) (eq_flip (liftV_ord j₀ l p))
  have b := g.replace (liftV_packed _) (eq_flip (liftV_ord n r p))
  apply Computes.replace _ (Packed.ground_packed (aleph0_le_aleph _) _ sz) (liftV_ord _ sz p)
  unfold Tagged.add
  apply Computes.typeOf (reads_lex P) _ _ (sum_type l r sz)
  exact Computes.two (sum_realizes P) _ a b
    ((Tagged.sum_iff (Segment.standard j₀ l) (Segment.standard n r) _).mpr rfl)

open Tower Tower.Syntax
variable {i : ℕ}

theorem shift {ρ η : Cardinal.{0}} (h : ρ ≤ base m) (k : η ≤ base (m+1))
    (inf : ℵ₀ ≤ ρ) (e : η = Order.succ ρ) (c : C.Ref (fun _ => Codec.carrier h))
    {f : Γ → Continuum.Index η} {u : C.Term (fun γ => Tuple.val k (f γ))}
    {j : Continuum.Index η} (hc : v c.slot = ground P ρ.ord)
    (a : Computes u v (pointAt P j) p) :
    Computes (Tagged.shift h k inf e c f u) v (pointAt P (Packing.shift inf e j).val) p := by
  have ac := (card_ord ρ).le.trans h
  have bc := Tuple.sizeOfRank k j
  have sm : (ρ.ord + Continuum.Index.rank j).card ≤ base m := by
    rw [card_add]
    exact (add_le_add ac bc).trans_eq (add_eq_self (aleph0_le_aleph _))
  have z : Packed (base m) (v c.slot) := by
    rw [hc]; exact Packed.ground_packed (aleph0_le_aleph _) _ ac
  have l := ref_value c z p
  rw [hc] at l
  rw [at_rank] at a
  rw [at_rank,Packing.shift_eq]
  unfold Tagged.shift
  apply Computes.congr
  exact Computes.addOrd ac bc sm l a

theorem number_value (h : i ≤ m+1) (v : C.Slot → Obj P) (n : ℕ) (p : P) :
    Computes (number (C := C) h n) v (pointAt P (Packing.nat (Tower.inf i) n)) p := by
  rw [at_rank]
  simp only [Packing.nat,Function.Embedding.coeFn_mk,Continuum.Index.rank_ofOrd]
  exact (numeral_value v n p).congr _

theorem tag_value (h : 1 ≤ m) {x : Γ → Points 1}
    {u : C.Term (fun γ => coord h (x γ))} {j : Points 1}
    (a : Computes u v (pointAt P j) p) (b : Bool) :
    Computes (tagCode h x u b) v (pointAt P (Tower.tag (j,b))) p := by
  let l := h.trans (Nat.le_succ _)
  have t := single (C := C) (g := fun _ => Packing.bit (Tower.inf 1) b)
    (mono l) (Tower.inf 1) (number_value (C := C) l v b.toNat p)
  exact (t.cons (g := x) a).rank

theorem triple_value (h : i ≤ m+1) {x y : Γ → Points i}
    {u : C.Term (fun γ => Tuple.val (mono h) (x γ))}
    {w : C.Term (fun γ => Tuple.val (mono h) (y γ))}
    {j k : Points i} (a : Computes u v (pointAt P j) p)
    (b : Computes w v (pointAt P k) p) (d : Bool) :
    Computes (tripleCode h x y u w d) v (pointAt P (triple i (j,k,d))) p := by
  have t := single (C := C) (g := fun _ => Packing.bit (Tower.inf i) d)
    (mono h) (Tower.inf i) (number_value (C := C) h v d.toNat p)
  exact ((t.cons (g := y) b).cons (g := x) a).rank

theorem cell_value (h : i+1 ≤ m) (c : C.Ref (fun _ => carrier (Nat.le_of_succ_le h)))
    {x y : Γ → Points (i+1)} {u : C.Term (fun γ => coord h (x γ))}
    {w : C.Term (fun γ => coord h (y γ))}
    {j k : Points (i+1)} (hc : v c.slot = ground P (base i).ord)
    (a : Computes u v (pointAt P j) p) (b : Computes w v (pointAt P k) p) (d : Bool) :
    Computes (cellCode h c x y u w d) v (pointAt P (cell i (j,k,d)).val) p :=
  shift _ _ _ _ c hc (triple_value (x := x) (y := y) (h.trans (Nat.le_succ _)) a b d)

theorem point_lift {ρ η : Cardinal.{0}} (l : ρ ≤ η) (j : Continuum.Index ρ) :
    pointAt P (Packing.lift l j) = pointAt P j := by
  rw [at_rank,at_rank,Packing.lift_eq]

theorem lift_value (h : i ≤ m) {x : Γ → Points i}
    {u : C.Term (fun γ => coord h (x γ))} {j : Points i}
    (a : Computes u v (pointAt P j) p) :
    Computes (Tower.Syntax.lift h x u) v
      (pointAt P (Packing.lift ((mono h).trans (Tower.next m)) j)) p := by
  rw [point_lift]
  exact a.congr _

variable (c : C.Ref (fun _ => top m)) {j : Γ → Index m} {w : C.Term (fun γ => idx (j γ))}
    {J : Index m}

theorem global_value (hc : v c.slot = ground P (base m).ord)
    (a : Computes w v (pointAt P J) p) :
    Computes (globalCode c j w) v
      (pointAt P (Tower.index m (Packing.shift (Tower.inf m) (FiniteHeight.succ m).symm J))) p := by
  have u := shift (η := base (m+1)) le_rfl le_rfl (Tower.inf m)
    (FiniteHeight.succ m).symm c (f := j) hc a
  rw [at_rank] at u
  rw [at_rank,Tower.index_eq]
  exact u.congr _

theorem upper_value {x y : Γ → Points m} {u : C.Term (fun γ => point (x γ))}
    {r : C.Term (fun γ => point (y γ))} {X Y : Points m}
    (hc : v c.slot = ground P (base m).ord) (a : Computes w v (pointAt P J) p)
    (k : Fin 3) (b : Computes u v (pointAt P X) p) (e : Computes r v (pointAt P Y) p) :
    Computes (upperCode c j w k x y u r) v (pointAt P (predicate m (J,k,X,Y)).val) p := by
  let f := Packing.lift (Tower.next m)
  have t := single (C := C) (g := fun γ => f (y γ)) le_rfl (Tower.inf (m+1))
    (lift_value (x := y) le_rfl e)
  have z := t.cons (g := fun γ => f (x γ)) (lift_value (x := x) le_rfl b)
  have a' := z.cons (g := fun _ => Packing.three (Tower.inf (m+1)) k)
    (number_value (C := C) le_rfl v k.val p)
  exact shift le_rfl le_rfl (Tower.inf m) (FiniteHeight.succ m).symm c hc
    (a'.cons (g := j) a).rank

theorem between_value (h : i ≤ m) {x y : Γ → Points i}
    {u : C.Term (fun γ => coord h (x γ))} {r : C.Term (fun γ => coord h (y γ))}
    {X Y : Points i} (hc : v c.slot = ground P (base m).ord)
    (a : Computes w v (pointAt P J) p) (k : Fin 3)
    (b : Computes u v (pointAt P X) p) (e : Computes r v (pointAt P Y) p) (d : Bool) :
    Computes (betweenCode h c j w k x y u r d) v (pointAt P (between h (J,k,X,Y,d))) p := by
  let f := Packing.lift ((mono h).trans (Tower.next m))
  have t := single (C := C) (g := fun _ => Packing.bit (Tower.inf (m+1)) d)
    le_rfl (Tower.inf (m+1)) (number_value (C := C) le_rfl v d.toNat p)
  have z := (t.cons (g := fun γ => f (y γ)) (lift_value (x := y) h e)).cons
    (g := fun γ => f (x γ)) (lift_value (x := x) h b)
  have a' := z.cons (g := fun _ => Packing.three (Tower.inf (m+1)) k)
    (number_value (C := C) le_rfl v k.val p)
  exact global_value c hc (a'.cons (g := j) a).rank

theorem bottom_value {η : Γ → Option (Points m)}
    {z : C.Term (fun γ => idx (position m (η γ)))} {k : Option (Points m)}
    (hc : v c.slot = ground P (base m).ord) (a : Computes w v (pointAt P J) p)
    (b : Computes z v (pointAt P (position m k)) p) (d : Bool) :
    Computes (bottomCode c j w η z d) v (pointAt P (bottom m (J,k,d))) p :=
  global_value c hc (triple_value (x := j) (y := fun γ => position m (η γ)) le_rfl a b d)

end Continuum.FiniteHeight.Values
end
