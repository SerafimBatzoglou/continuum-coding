module

public import Continuum.TreeBounds

/-! # The simultaneous end-extension forcing J of §8 -/

@[expose] public section
noncomputable section
namespace Continuum.Sealing
open Cardinal Set Stem

variable {θ ρ : Cardinal.{0}} {I K : Type} (A : Arithmetic θ ρ)

include A in
theorem Arithmetic.has_root : ∃ a : Approx θ ρ, ∀ b, b ≤ a := by
  have pos := aleph0_pos.trans A.high.unct
  let o : Index ρ := Index.ofOrd 0 (Cardinal.lt_ord.mpr (by simpa using pos))
  have least (i : Index ρ) : o ≤ i := le_of_not_gt fun h => by
    have := Index.rank_lt_rank.mpr h
    rw [show Index.rank o = 0 from Index.rank_ofOrd _] at this
    simp at this
  have trivial (x : Set (Index ρ)) : x ∩ Iio o = ∅ :=
    eq_empty_of_forall_notMem fun i hi => (least i).not_gt hi.2
  let a : Approx θ ρ :=
    ⟨o,{∅},by rintro _ rfl; exact empty_subset _,
     by rw [mk_singleton]; exact one_le_aleph0.trans A.reg.aleph0_le,
     singleton_nonempty _,fun _ _ i h => ((least i).not_gt h).elim,by
       intro s _ _ sub
       refine ⟨∅,rfl,fun t ht => ?_⟩
       obtain ⟨_,_,rfl,f⟩ := sub t ht
       exact f⟩
  refine ⟨a,fun b => Approx.le_of_top (least _) ?_ ?_⟩
  · rintro _ rfl
    obtain ⟨x,hx⟩ := b.inhabited
    exact ⟨x,hx,(trivial x).trans (trivial ∅).symm⟩
  · exact fun x _ => ⟨∅,rfl,(trivial ∅).trans (trivial x).symm⟩

def Arithmetic.root : Approx θ ρ := A.has_root.choose

theorem Arithmetic.root_le (a : Approx θ ρ) : a ≤ A.root := A.has_root.choose_spec a

structure J (A : Arithmetic θ ρ) (I : Type) where
  val : I → Approx θ ρ
  small : #{i | val i ≠ A.root} < ρ

namespace J

variable {A}

def supp (p : J A I) := {i | p.val i ≠ A.root}

instance : Preorder (J A I) := Preorder.lift val

instance : OrderTop (J A I) where
  top := ⟨fun _ => A.root,by simp; exact aleph0_pos.trans A.high.unct⟩
  le_top _ _ := A.root_le _

theorem outside {p : J A I} {i} (h : i ∉ p.supp) : p.val i = A.root := not_not.mp h

theorem replace (p : J A I) {u : Set I} (sz : #u < ρ) (v : u → Approx θ ρ) :
    ∃ q : J A I, (∀ i : u, q.val i.val = v i) ∧ ∀ i ∉ u, q.val i = p.val i := by
  classical
  let f (i : I) := if h : i ∈ u then v ⟨i,h⟩ else p.val i
  have sub : {i | f i ≠ A.root} ⊆ u ∪ p.supp := by
    intro i hi
    by_cases h : i ∈ u
    · exact Or.inl h
    · exact Or.inr (by simpa [f,h,supp] using hi)
  have small := (mk_le_mk_of_subset sub).trans_lt ((mk_union_le _ _).trans_lt
    (add_lt_of_lt A.high.unct.le sz p.small))
  exact ⟨⟨f,small⟩,fun i => by simp [f,i.property],fun i h => by simp [f,h]⟩

theorem lower (p : K → J A I) (size : #K < ρ) (dir : Directed (· ≥ ·) p) :
    ∃ q : J A I, ∀ k, q ≤ p k := by
  cases isEmpty_or_nonempty K with
  | inl _ => exact ⟨⊤,fun k => isEmptyElim k⟩
  | inr _ =>
    let u := ⋃ k, (p k).supp
    have sz : #u < ρ := (card_iUnion_lt_iff_forall_of_isRegular A.high.reg size).mpr
      fun k => (p k).small
    have d (i : u) : Directed (· ≥ ·) (fun k => (p k).val i.val) := by
      intro k l
      obtain ⟨m,x,y⟩ := dir k l
      exact ⟨m,x i.val,y i.val⟩
    choose f hf using fun i : u =>
      Approx.lower _ A.reg A.eq (A.few _) (d i) size
    obtain ⟨q,hq,_⟩ := replace (⊤ : J A I) sz f
    refine ⟨q,fun k i => ?_⟩
    by_cases hi : i ∈ u
    · rw [hq ⟨i,hi⟩]
      exact hf _ k
    · rw [outside (p := p k) (fun h => hi (mem_iUnion.mpr ⟨k,h⟩))]
      exact A.root_le _

theorem closed : ShortClosed ρ (J A I) :=
  fun i p anti => lower p (Index.small i) anti.directed_ge

theorem knaster : PairKnaster (Order.succ ρ) (J A I) := by
  intro K p big
  have large := Order.succ_le_iff.mp big
  obtain ⟨r,t,sys,ht⟩ := Delta.large_system A.high.reg
    (by rw [← A.eq]; apply Delta.successor_roots A.reg.aleph0_le; rw [A.eq,A.power])
    (fun k => (p k).supp) large (fun k => (p k).small)
  have hr : #r < ρ := by
    obtain ⟨i⟩ := mk_ne_zero_iff.mp ((aleph0_pos.trans A.high.unct).trans ht).ne'
    exact (mk_le_mk_of_subset (sys.1 _ i.property)).trans_lt (p i.val).small
  have count : #(↥r → Approx θ ρ) ≤ ρ := by
    rw [mk_arrow,lift_id,lift_id]
    exact (power_le_power_right A.approximations).trans
      ((power_le_power_left (aleph0_pos.trans A.high.unct).ne' (A.small hr)).trans_eq A.power)
  obtain ⟨s,st,hs,agree⟩ := Delta.thin A.high.unct.le t ht
    (fun k (i : r) => (p k).val i.val) count
  refine ⟨s,Order.succ_le_iff.mpr hs,?_⟩
  intro i hi j hj
  by_cases e : i = j
  · exact ⟨p i,le_rfl,e ▸ le_rfl⟩
  obtain ⟨q,hq,out⟩ := replace (p j) (p i).small
    (fun k : (p i).supp => (p i).val k.val)
  refine ⟨q,?_,?_⟩
  · intro k
    by_cases h : k ∈ (p i).supp
    · exact (hq ⟨k,h⟩).le
    · rw [outside h]
      exact A.root_le _
  · intro k
    by_cases h : k ∈ (p i).supp
    · by_cases m : k ∈ (p j).supp
      · have kr := sys.2 _ (st hi) _ (st hj) e ⟨h,m⟩
        exact ((hq ⟨k,h⟩).trans (congrFun (agree i hi j hj) ⟨k,kr⟩)).le
      · rw [outside m]
        exact A.root_le _
    · exact (out k h).le

theorem display (p : J A I) {u : Set I} (sz : #u < ρ) (b : Index ρ) :
    ∃ q ≤ p, ∃ h > b, ∀ i : u, (q.val i.val).height = h := by
  obtain ⟨c,hc⟩ := A.high.strict_bound sz fun i : u => (p.val i.val).height
  obtain ⟨d,hd⟩ := A.high.strict_bound (show #Unit < ρ by
    rw [mk_unit]; exact one_lt_aleph0.trans A.high.unct) (fun _ => b)
  let h := max c d
  choose v le eq using fun i : u => (p.val i.val).raise (h := h) A.reg A.eq (A.few _)
    ((hc i).le.trans (le_max_left _ _))
  obtain ⟨q,hq,out⟩ := replace p sz v
  refine ⟨q,?_,h,(hd ()).trans_le (le_max_right _ _),fun i => by rw [hq,eq]⟩
  intro i
  by_cases m : i ∈ u
  · exact (hq ⟨i,m⟩).le.trans (le _)
  · exact (out _ m).le

/-- A size bound for the later preparation, with the support encoded
together with its values. -/
theorem size {κ : Cardinal.{0}} (hs : ρ ≤ κ) (hi : #I ≤ κ) :
    #(J A I) ≤ κ ^ θ := by
  let g (p : J A I) := (fun i : p.supp => (i.val,p.val i.val))
  let f : J A I → {s : Set (I × Approx θ ρ) // #s ≤ θ} :=
    fun p => ⟨range (g p),mk_range_le.trans (A.small p.small)⟩
  have agree {p q : J A I} (e : f p = f q) {i} (m : i ∈ p.supp) : p.val i = q.val i := by
    have h : range (g p) = range (g q) := congrArg Subtype.val e
    have mem : (i,p.val i) ∈ range (g q) := by rw [← h]; exact mem_range_self (f := g p) ⟨i,m⟩
    obtain ⟨j,hj⟩ := mem
    obtain ⟨rfl,r⟩ := Prod.mk.inj hj
    exact r.symm
  have inj : Function.Injective f := by
    intro p q e
    have h : p.val = q.val := by
      funext i
      by_cases m : i ∈ p.supp
      · exact agree e m
      by_cases n : i ∈ q.supp
      · exact (agree e.symm n).symm
      exact (outside m).trans (outside n).symm
    cases p; cases q; congr
  refine (mk_le_of_injective inj).trans ((mk_bounded_set_le _ _).trans
    (power_le_power_right (max_le ?_ (A.high.unct.le.trans hs))))
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' hi (A.approximations.trans hs)).trans_eq
    (mul_eq_self (A.high.unct.le.trans hs))

end Continuum.Sealing.J
end
