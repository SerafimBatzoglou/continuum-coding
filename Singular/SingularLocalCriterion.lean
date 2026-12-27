import SingularParamResult
/-! The prefix arguments need collection only at the cardinal being coded.
A small initial forcing may collapse smaller cardinals. -/
open Continuum.FiniteHeight.Template.Boolean (inj inj_subst read_vec give_vec truth_sub)
open Continuum.FiniteHeight.Template
noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

open Language.Matrix (add)
open Iteration.Final


variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}
variable {H : Obj P → Value P}
theorem localIndex (cap : Collects (aleph m) P) {f : Obj P} (ord : (ordinalValue b).atCond p)
    (sz : (inj b (topSet P m) f).atCond p) : ∃ i : Positions m, ∃ q ≤ p,
      (b =ᴮ (atOrd P m i).val).atCond q := by
  obtain ⟨q,l,c,e⟩ := Iteration.Prescribe.decide_ordinal b p ((Internal.ordinal_iff ..).mp ord)
  have cv := (cover_iff _ f (aleph m) q).mp
    (inj_subst e (eq_refl _ _) (Value.down _ l sz))
  have lt : c < (aleph (m+1)).ord := by
    rw [← succ_aleph]
    by_contra! le
    have bd := covered_bound (aleph0_le_aleph m) cap cv
      (slot P (κ := Order.succ (aleph m)))
      (fun i => mem_lt (i.toOrd.property.trans_le le) q) (fun _ _ _ _ w => slot_eq w)
    exact (Order.lt_succ _).not_ge ((mk_ord_toType _).ge.trans bd)
  refine ⟨Ordinal.ToType.mk ⟨c,lt⟩,q,l,?_⟩
  simpa only [atOrd,below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using e

theorem ListAt.prefix_soundLocal (a : ListAt p D G) (c : Certified p G φ) (cap : Collects (aleph m) P)
    (l : q ≤ p) (h : (prefixCheck m φ A bag).atCond q) :
    dense q fun r => ∃ i, RangeAt G A i r := by
  rw [prefix_value] at h
  intro r d
  obtain ⟨s,k,b,_,t⟩ := (some_at ..).mp h r d
  obtain ⟨v,u,_,_,ord,sz,both⟩ := (some_at ..).mp t s le_rfl
  obtain ⟨i,w,z,e⟩ := localIndex cap ord sz
  have wr := z.trans (u.trans k)
  exact ⟨w,wr,i,a.range_of_both c (wr.trans (d.trans l)) e (Value.down _ z both)⟩

theorem ListAt.segmentsLocal (a : ListAt p D G) (c : Certified p G φ)
    (cap : Collects (aleph m) P) {H : Obj P → Value P}
    (inc : ∀ x, Packed (aleph m) x → H x = ⊤) (A : Obj P) :
    Same p (query m A (Prefix.formula φ) H) (segment D G A) := by
  intro q l
  rw [a.proper_ranges cap l]
  constructor
  · intro h r d
    obtain ⟨s,k,_,_,g⟩ := (some_at ..).mp h r d
    obtain ⟨t,o,i,b⟩ := a.prefix_soundLocal c cap (k.trans (d.trans l)) g s le_rfl
    exact ⟨t,o.trans k,i,b⟩
  · intro h
    apply Value.regular
    intro r d
    obtain ⟨s,k,i,b⟩ := h r d
    obtain ⟨t,o,B,w,e,u⟩ := a.prefix_complete c cap i s (k.trans (d.trans l))
    have eq := e.eq (b.down o)
    refine ⟨t,o.trans k,query_subst eq (pick_at w.val ⟨?_,u⟩)⟩
    rw [inc w.val w.property]
    trivial

theorem ListAt.compare_splitLocal (a : ListAt p D G) (c : Certified p G φ)
    (cap : Collects (aleph m) P) (inc : ∀ x, Packed (aleph m) x → H x = ⊤)
    (l : q ≤ p) (dy : (D y).atCond q) :
    (comparison m (Catalog.splitTest φ) H x y).atCond q ↔ (earlier G x y).atCond q := by
  constructor
  · intro h
    apply Value.regular
    intro r d
    obtain ⟨s,k,b,_,u⟩ := (some_at ..).mp h r d
    obtain ⟨v,f,t,g⟩ := read_vec _ (splitBody φ) u s le_rfl
    rw [split_body (φ := φ) m x y b t] at g
    have vq := f.trans (k.trans d)
    obtain ⟨w,e,i,j⟩ := a.prefix_soundLocal c cap (vq.trans l) g.1 v le_rfl
    obtain ⟨z,o,n,m⟩ := (some_at ..).mp (a.first_total l dy) w (e.trans vq)
    have big : i ≤ n := le_of_not_gt fun lt => g.2.2 z (o.trans e)
      ((j y z o).mpr ((initial_iff m).mpr lt))
    have left := (j x z o).mp (Value.down _ (o.trans e) g.2.1)
    obtain ⟨z',b',j',lt,n'⟩ := initial_at.mp left z le_rfl
    exact ⟨z',b'.trans (o.trans (e.trans (f.trans k))),pick_at n
      ⟨pick_at (⟨j',lt.trans_le big⟩ : Set.Iio n) n',Value.down _ b' m⟩⟩
  · intro h
    apply Value.regular
    intro r d
    obtain ⟨s,k,i,u,f⟩ := (some_at ..).mp h r d
    obtain ⟨v,b,A,w,e,t⟩ := a.prefix_complete c cap i s (k.trans (d.trans l))
    refine ⟨v,b.trans k,give_split inc A w t ((e x v le_rfl).mpr (Value.down _ b u)) ?_⟩
    exact fun z o m => f.2 z (o.trans b) ((e y z o).mp m)

theorem ListAt.signsLocal (a : ListAt p D G) (c : Certified p G φ)
    (cap : Collects (aleph m) P) {full : Bool} (scope : InScope p m D full) (l : q ≤ p)
    (hx : (hereditary (aleph (m+1)) x).atCond q) (hy : (hereditary (aleph (m+1)) y).atCond q) :
    let H := hereditary (P := P) (aleph (m+1))
    ((comparison m (Catalog.positive full φ) H x y).atCond q ↔ (earlier G x y).atCond q) ∧
    ((comparison m (Catalog.negative full φ) H x y).atCond q ↔ (earlier G x y)ᶜ.atCond q) := by
  intro H
  have inc := admits_packed (aleph0_le_aleph _) cap (aleph_lt_aleph.mpr (show m < m+1 by rw [← Order.succ_eq_add_one]; exact Order.lt_succ _))
  rw [good_sign,bad_sign _ _ inc,inf_at,scope _ _ _ l hx hy,imp_at]
  constructor
  · exact ⟨fun h => (a.compare_splitLocal c cap inc l h.1.2).mp h.2,fun h =>
      ⟨a.typed l h,(a.compare_splitLocal c cap inc l (a.typed l h).2).mpr h⟩⟩
  constructor
  · intro h r d b
    have rp := d.trans l
    have t := a.typed rp b
    obtain ⟨s,k,e|e⟩ := h r d ((scope x y r rp (Value.down _ d hx)
      (Value.down _ d hy)).mpr t) r le_rfl
    · exact a.different rp b s k e
    have sp := k.trans rp
    have back := (a.compare_splitLocal c cap inc sp (Value.down _ k t.1)).mp e
    exact a.different sp (a.transitive sp (Value.down _ k b) back) s le_rfl (eq_refl _ _)
  · intro h r d u
    have rp := d.trans l
    have t := (scope x y r rp (Value.down _ d hx) (Value.down _ d hy)).mp u
    apply Value.regular
    intro s k
    obtain ⟨w,b,f|f⟩ := a.total rp t.1 t.2 s k
    · exact (h w (b.trans (k.trans d)) f).elim
    obtain ⟨z,e,v|v⟩ := f w le_rfl
    · exact ⟨z,e.trans b,left_at v⟩
    have zr := e.trans (b.trans k)
    exact ⟨z,e.trans b,right_at ((a.compare_splitLocal c cap inc (zr.trans rp)
      (Value.down _ zr t.1)).mpr v)⟩

theorem ListAt.goodLocal (a : ListAt p D G) (c : Certified p G φ)
    (cap : Collects (aleph m) P) {full : Bool} (scope : InScope p m D full) :
    GoodAt p D G full φ := by
  have bound := fun x q l h => a.bounded c cap (x := x) (q := q) l h
  obtain ⟨B,k,o⟩ := a.order_type cap
  obtain ⟨E,eq⟩ := k.as_function bound
  refine ⟨a.as_relation bound,fun _ _ _ l => a.typed l,fun _ _ _ l => a.different l,
    fun _ _ _ _ l => a.transitive l,fun _ _ _ l h => a.total l h.1 h.2,
    fun S _ l => a.least l S,⟨B,E,k,eq,o⟩,a.segmentsLocal c cap (fun _ _ => rfl),
    fun _ _ _ l => a.signsLocal c cap scope l⟩

end Continuum.FiniteHeight.Transfinite
end
