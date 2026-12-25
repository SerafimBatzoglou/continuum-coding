import Continuum.RaisedReadPrefix

/-! # A small certificate for the exact range of a short prefix -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Preparation.Batch (width infinite height_le)
open Template Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : NodeAt (m+1) → Obj P → Value P}
    {x y z : Obj P} {i j : NodeAt (m+1)}

open Language.Matrix (add)
open Iteration.Final
variable {F : Language.Matrix (Params m)}

variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}

open BooleanTest.Game (insert_packed)

theorem prefix_graph (s : Batch.AdjustedLevels P m) {i : ℕ} (l : i ≤ m)
    {a : Ordinal.{0}} (h : a < (Batch.height (i+1)).ord) (r : P) :
    ∃ f : Obj P, Packed (width (m)) f ∧
      (inj (ground P a) (ground P (Batch.height i).ord) f).atCond r := by
  have b : #a.ToType ≤ width i := by rw [mk_toType,Ordinal.card_le_iff]; exact h
  obtain ⟨H⟩ := s.collapsed i l _ b
  rw [ground_eq P a]
  have sz := b.trans (Batch.increasing.monotone l)
  refine ⟨_,Packed.of_members (infinite (m)) ?_ ?_,(cover_iff ..).mpr (H.covers _ r)⟩
  · change #(a.ToType × NodeAt i) ≤ width (m)
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
    exact (mul_le_mul' sz (width_bound l)).trans_eq (mul_eq_self (infinite _))
  intro j
  refine Packed.pair (infinite _) (Packed.ground_packed (infinite _) _ ?_) (packed_point (width_bound l) _)
  exact (Ordinal.card_le_card j.1.toOrd.property.le).trans ((mk_toType a).ge.trans sz)

theorem pack_prefix (lev : Batch.AdjustedLevels P m) {T : Type} (size : #T ≤ width m)
    (j : T → Set.Iio i) (u : T → P) (y w : T → Entry m P)
    (ok : ∀ t, (checksRow m φ (atOrd P m (j t).val).val (y t).val (w t).val).atCond (u t))
    (pred : ∀ k : Set.Iio i, ∀ r ≤ q, ∃ t, j t = k ∧ Compatible r (u t)) :
    ∃ A bag : Entry m P, (prefixCheck m φ A.val bag.val).atCond q ∧
      (bothWays m φ A.val (atOrd P m i).val bag.val).atCond q := by
  let B := atOrd P m i
  have inf := infinite m
  obtain ⟨f,sz,hf⟩ := prefix_graph lev le_rfl i.toOrd.property q
  let A : Obj P := .mk T (objects y) (fun t => cone (u t))
  have sa : Packed (width m) A := Packed.of_members inf size (fun t => (y t).property)
  let bag := insert B.val (insert f (family (objects w)))
  have sb : Packed (width m) bag := insert_packed inf B.property (insert_packed inf sz
    (Packed.of_family inf _ size (fun t => (w t).property)))
  have use (t : T) (s : P) (l : s ≤ u t) :
      ((w t).val ∈ᴮ bag ⊓ checksRow m φ (atOrd P m (j t).val).val (y t).val (w t).val).atCond s := by
    rw [bSet.mem_insert1,bSet.mem_insert1]
    exact ⟨right_at (right_at (family_entry (objects w) t s)),Value.down _ l (ok t)⟩
  suffices b : (bothWays m φ A B.val bag).atCond q by
    refine ⟨⟨A,sa⟩,⟨bag,sb⟩,?_,b⟩
    rw [prefix_value]
    refine pick_at B.val ⟨?_,pick_at f ⟨?_,(Internal.ordinal_iff ..).mpr (ground_ord _ _),hf,b⟩⟩
    · rw [bSet.mem_insert1]
      exact left_at (eq_refl _ _)
    · rw [bSet.mem_insert1,bSet.mem_insert1]
      exact right_at (left_at (eq_refl _ _))
  constructor
  · apply (all_at ..).mpr
    intro z
    apply (imp_at ..).mpr
    intro r l a
    apply (some_at ..).mpr
    intro s d
    obtain ⟨v,b,k,h,e⟩ := in_prefix (i := i) a s d
    obtain ⟨t,eq,r',g,m⟩ := pred ⟨k,h⟩ v (b.trans (d.trans l))
    have chk := (use t r' m).2
    rw [eq] at chk
    have mem : ((y t).val ∈ᴮ A).atCond r' :=
      entry_mem A t (fun _ l => ⟨_,le_rfl,l.trans m⟩)
    exact ⟨r',g.trans b,_,mem,pick_at (w t).val ⟨(use t r' m).1,
      check_congr (eq_flip (Value.down _ g e)) (eq_refl _ _) chk⟩⟩
  · apply (all_at ..).mpr
    intro x
    apply (imp_at ..).mpr
    intro r _ a
    apply (some_at ..).mpr
    intro s d
    obtain ⟨v,b,t,h,e⟩ := (raw_member ..).mp a s d
    change T at t
    obtain ⟨r',g,m⟩ := h v le_rfl
    have c := use t r' m
    exact ⟨r',g.trans b,_,prefix_mem (j t).property r',pick_at (w t).val
      ⟨c.1,check_congr (eq_refl _ _) (eq_flip (Value.down _ g e)) c.2⟩⟩



theorem ListAt.prefix_complete (a : ListAt p D G) (c : Certified p G φ)
    (lev : Batch.AdjustedLevels P m) (cap : CollectsAt (width m) P) (i : NodeAt (m+1)) :
    dense p fun q => ∃ A bag : Entry m P, RangeAt G A.val i q ∧
      (prefixCheck m φ A.val bag.val).atCond q := by
  intro r l
  let S (k : Set.Iio i) := {s : P | ∃ y w : Entry m P,
    (checksRow m φ (atOrd P m k.val).val y.val w.val).atCond s}
  obtain ⟨q,d,t,sub,size,pred⟩ := cap.select (infinite m) (short i) S r
  let T := Σ k, ↥(t k)
  let u (z : T) := z.2.val
  choose y w ok using fun z : T => show ∃ y w : Entry m P,
    (checksRow m φ (atOrd P m z.1.val).val y.val w.val).atCond (u z) from sub z.1 z.2.property
  have many (k : Set.Iio i) (s) (b : s ≤ q) : ∃ z : T, z.1 = k ∧ Compatible s (u z) := by
    have sp := b.trans (d.trans l)
    obtain ⟨v,e,x,g⟩ := (some_at ..).mp (a.supply k.val) s sp
    obtain ⟨o,h,Y,W,_,m⟩ := c.give _ _ v (e.trans sp) g v le_rfl
    obtain ⟨j,n,f,u,v⟩ := pred k o (h.trans (e.trans b)) ⟨Y,W,m⟩
    exact ⟨⟨k,j,n⟩,rfl,f,u.trans (h.trans e),v⟩
  obtain ⟨A,bag,h,k⟩ := pack_prefix lev size Sigma.fst u y w ok many
  exact ⟨q,d,A,bag,a.range_of_both c (d.trans l) (eq_refl _ _) k,h⟩

end Continuum.FiniteHeight.Raised
end
