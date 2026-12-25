import Continuum.PowerLists
import Continuum.WitnessUnion

/-! # The successor ordinal during adjustments which may collapse larger cardinals -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName.Internal
open Cardinal Value bSet Preparation Fol
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {κ μ : Cardinal.{0}} {m n : ℕ}

omit [Nonempty P] in
theorem no_partial (pr : Preserved P μ) (lt : κ < μ)
    (f : Index κ → Index μ → Value P)
    (single : ∀ q ≤ p, ∀ i x y, (f i x).atCond q → (f i y).atCond q → x = y)
    (onto : ∀ y, (⨆ i, f i y).atCond p) : False := by
  obtain ⟨d⟩ := mk_ne_zero_iff.mp
    (show #(Index μ) ≠ 0 by rw [show #(Index μ) = μ from mk_ord_toType _]; exact (zero_le.trans_lt lt).ne')
  let F (i : Index κ) (y : Index μ) := f i y ⊔ ((⨆ x, f i x)ᶜ ⊓ Value.const P (y = d))
  apply pr _ (ord_strictMono lt) p F
  · intro i
    apply Value.regular
    intro q _
    obtain ⟨r,k,h⟩ := Value.casesAt (⨆ x, f i x) q
    rcases h with h|h
    · obtain ⟨s,l,y,t⟩ := (some_at ..).mp h r le_rfl
      exact ⟨s,l.trans k,pick_at y (left_at t)⟩
    · exact ⟨r,k,pick_at d (right_at ⟨h,rfl⟩)⟩
  · intro q l i x y a b
    obtain ⟨r,k,u⟩ := a q le_rfl
    obtain ⟨s,j,v⟩ := b r k
    rcases u with u|u <;> rcases v with v|v
    · exact single _ (j.trans (k.trans l)) _ _ _ (Value.down _ j u) v
    · exact (v.1 s le_rfl (pick_at x (Value.down _ j u))).elim
    · exact (u.1 s j (pick_at y v)).elim
    · exact (show x = d from u.2).trans (show y = d from v.2).symm
  · intro y
    exact le_cone.mp ((le_cone.mpr (onto y)).trans (iSup_mono fun i => le_sup_left))

theorem covered_lt (gap : κ < μ) (pr : Preserved P μ) {a : Ordinal.{0}}
    {z f : Obj P} (tr : TransitiveAt z p) (cv : CoveredAt κ z f p)
    (hz : (ground P a ∈ᴮ z).atCond p) : a < μ.ord := by
  by_contra! h
  have mem (i : Index μ) : (slot P i ∈ᴮ z).atCond p :=
    tr _ _ p le_rfl hz (mem_lt (i.toOrd.property.trans_le h) p)
  let F (j : Index κ) (i : Index μ) := bSet.pair (slot P i) (slot P j) ∈ᴮ f
  refine no_partial (p := p) pr gap F ?_ ?_
  · intro q l j i k u v
    exact slot_eq (cv.2 _ _ j q l (Value.down _ l (mem i)) (Value.down _ l (mem k)) u v)
  · exact fun i => (some_at ..).mpr (cv.1 _ p le_rfl (mem i))



theorem member_lt (gap : κ < μ) (pr : Preserved P μ) (x : Obj P)
    (ord : OrdAt x p) {z f : Obj P} (tr : TransitiveAt z p) (cv : CoveredAt κ z f p)
    (hz : (x ∈ᴮ z).atCond p) : (x ∈ᴮ ground P μ.ord).atCond p := by
  induction x generalizing p with
  | mk I g v ih =>
    let x : Obj P := .mk I g v
    let a := μ.ord
    have sub (y : Obj P) (q : P) (qp : q ≤ p) (h : (y ∈ᴮ x).atCond q) :
        (y ∈ᴮ ground P a).atCond q := by
      apply Value.regular
      intro r rq
      obtain ⟨s,sr,i,vi,e⟩ := (raw_member ..).mp h r rq
      have sp := sr.trans (rq.trans qp)
      have m := entry_mem x i vi
      have t : TransitiveAt z s := fun _ _ _ l => tr _ _ _ (l.trans sp)
      have c : CoveredAt κ z f s :=
        ⟨fun _ _ l => cv.1 _ _ (l.trans sp),fun _ _ _ _ l => cv.2 _ _ _ _ (l.trans sp)⟩
      have b := ih i (ord_member ord sp m) t c (tr _ _ s sp (Value.down _ sp hz) m)
      exact ⟨s,sr,mem_subst (eq_flip e) (eq_refl _ _) b⟩
    apply (mem_ground ..).mpr
    intro q qp
    obtain ⟨r,rq,b,_,e⟩ := cut (a := a) x (p := q)
      (fun y z s sq => ord.1 y z s (sq.trans qp)) (fun y s sq => sub y s (sq.trans qp))
    have rp := rq.trans qp
    have t : TransitiveAt z r := fun _ _ _ l => tr _ _ _ (l.trans rp)
    have c : CoveredAt κ z f r :=
      ⟨fun _ _ l => cv.1 _ _ (l.trans rp),fun _ _ _ _ l => cv.2 _ _ _ _ (l.trans rp)⟩
    exact ⟨r,rq,b,covered_lt gap pr t c (mem_subst e (eq_refl _ _) (Value.down _ rp hz)),e⟩

theorem successor_from_covers (gap : κ < μ) (pr : Preserved P μ)
    (covers : ∀ a : Ordinal.{0}, a < μ.ord → ∀ r : P,
      ∃ f, CoveredAt κ (family (below P (Order.succ a))) f r) (x : Obj P) :
    ordinalValue x ⊓ small x (ground P κ.ord) = x ∈ᴮ ground P μ.ord := by
  apply Value.ext
  intro p
  rw [inf_at,ordinal_iff,small_iff]
  constructor
  · rintro ⟨o,t⟩
    apply Value.regular
    intro q l
    obtain ⟨s,k,z,f,m,r,u⟩ := t q l
    have a := (ordinal_iff ..).mp (Value.down _ (k.trans l) ((ordinal_iff ..).mpr o))
    exact ⟨s,k,member_lt gap pr x a r u m⟩
  · intro b
    rw [← ordinal_iff,← small_iff,← inf_at]
    apply Value.regular
    intro q l
    obtain ⟨r,k,a,lt,e⟩ := (mem_ground ..).mp b q l
    refine ⟨r,k,(ordinal_iff x r).mpr (ord_eq_subst (eq_flip e) (ground_ord a r)),
      (small_iff ..).mpr ?_⟩
    intro s d
    obtain ⟨f,hf⟩ := covers a lt s
    rw [← ground_eq] at hf
    exact ⟨s,le_rfl,_,f,mem_subst (eq_flip (Value.down _ d e)) (eq_refl _ _)
      (mem_lt (Order.lt_succ a) s),ground_transitive _ s,hf⟩

theorem successor_preserved (inf : ℵ₀ ≤ κ) (pr : Preserved P (Order.succ κ)) (x : Obj P) :
    ordinalValue x ⊓ small x (ground P κ.ord) = x ∈ᴮ ground P (Order.succ κ).ord := by
  apply successor_from_covers (Order.lt_succ κ) pr
  intro a lt r
  apply family_cover
  rw [mk_toType,Ordinal.card_le_iff]
  exact (isSuccLimit_ord (inf.trans (Order.le_succ κ))).succ_lt lt

theorem lower_ground (bound : κ ≤ 2 ^ μ) :
    compare (ground P κ.ord) (bv_powerset (ground P μ.ord)) = ⊤ := by
  obtain ⟨e⟩ : Nonempty (Index κ ↪ Set (Index μ)) :=
    (le_def _ _).mp (by rw [mk_set,show #(Index μ) = μ from mk_ord_toType _,
      show #(Index κ) = κ from mk_ord_toType _]; exact bound)
  let A := Coordinates.ord P μ.ord
  let g (j : Index κ) (i : Index μ) := Value.const P (i ∈ e j)
  let b (j) := A.write (g j)
  have entry (i : Index μ) (j : Index κ) (p : P) :
      (A.point i ∈ᴮ b j).atCond p ↔ i ∈ e j := by
    change (A.trace (A.write (g j)) i).atCond p ↔ _
    rw [A.trace_write]
    rfl
  rw [slots,slots]
  apply compare_lower _ _ b (fun j => A.power (g j))
  intro j k p h
  apply e.injective
  ext i
  rw [← entry i j p,← entry i k p]
  exact ⟨mem_subst (eq_refl _ _) h,mem_subst (eq_refl _ _) (eq_flip h)⟩


end Continuum.SmallName.Internal
end
