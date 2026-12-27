import OmegaAD.BooleanRows

/-! The marker at a single later row fixes the entire earlier list of
positions. This works without assuming countable distributivity. -/
noncomputable section
namespace OmegaAD.Forcing
open Cardinal Set Continuum Value SmallName
variable {P : Type} [Preorder P] {p q r : P} {A B : Name P}
  {L : Layout} {on : Bool} {e : Table}

def Bounded (A B : Name P) : Value P :=
  ⨆ b : I, ⨅ x : Ici b, (A x.val ⊓ B x.val)ᶜ

def Unbounded (A : Name P) : Value P := ⨅ i : I, ⨆ j : Ici i, A j.val

def AD (F : Name P → Value P) : Value P :=
  (⨅ A, (F A)ᶜ ⊔ Unbounded A) ⊓
    ⨅ A, ⨅ B, (F A ⊓ F B ⊓ (Equal A B)ᶜ)ᶜ ⊔ Bounded A B

theorem Scan.initial_bound (h : Scan L on e A p) (u : e.Single)
    {a i : I} {t : Bool} (ha : (A (L.mark (a,i,t))).atCond p) :
    ∃ b : I, ∀ s ≤ p, ∀ d < a, ∀ j v, (A (L.mark (d,j,v))).atCond s →
      L.mark (d,j,v) < b := by
  classical
  have hit := (h.control p le_rfl _ _ _ ha).2.1
  have choose_row (d : Iio a) : ∃ j v, ∃ s ≤ p, (A (L.mark (d.val,j,v))).atCond s := by
    obtain ⟨s,sp,j,v,m⟩ := h.total p le_rfl d.val
    exact ⟨j,v,s,sp,m⟩
  choose j v s sp m using choose_row
  obtain ⟨b,hb⟩ := smallBound (Index.small a) fun d => L.mark (d.val,j d,v d)
  refine ⟨b,?_⟩
  intro r rp d da k w hw
  let z : Iio a := ⟨d,da⟩
  have pick {k : I} {w : Bool} {r : P} (l : r ≤ p) (m' : (A (L.mark (d,k,w))).atCond r) :
      e.Hit (e.word i) d k ∧ (w = true ↔ d ∈ e.word i) := by
    obtain ⟨len,ag,bit⟩ := h.control r l _ _ _ m'
    exact ⟨⟨len,fun x xd => (ag x xd r le_rfl).symm.trans (hit x (xd.trans da) r l)⟩,
      (bit r le_rfl).symm.trans (hit d da r l)⟩
  obtain ⟨hk,bk⟩ := pick rp hw
  obtain ⟨hj,bj⟩ := pick (sp z) (m z)
  have ij := u _ _ _ _ hk hj
  have vw : w = v z := Bool.eq_iff_iff.mpr (bk.trans bj.symm)
  rw [ij,vw]
  exact hb z

theorem Scan.bounded (h : Scan L on e A p) (k : Scan L on e B p)
    (u : e.Single) (ne : ((Equal A B)ᶜ).atCond p) : (Bounded A B).atCond p := by
  apply (some_at ..).mpr
  intro s sp
  have n : ¬ Same (Read L A) (Read L B) s :=
    fun e => ne s sp (eq_at.mpr ((h.down sp).same (k.down sp) u e))
  obtain ⟨r,rs,d,split⟩ := force_difference n
  obtain ⟨a,da⟩ := regular_mu.no_max.exists_gt d
  obtain ⟨q,qr,i,t,ha⟩ := h.total r (rs.trans sp) a
  have qp := qr.trans (rs.trans sp)
  obtain ⟨b,hb⟩ := (h.down qp).initial_bound u ha
  refine ⟨q,qr.trans rs,max b a,(all_at ..).mpr ?_⟩
  intro x v vq hv
  have vp := vq.trans qp
  have dv : ¬ ((Read L A d).atCond v ↔ (Read L B d).atCond v) := split v (vq.trans qr)
  rcases x with ⟨x,hx⟩
  change (A x).atCond v ∧ (B x).atCond v at hv
  change max b a ≤ x at hx
  by_cases m : x ∈ range L.mark
  · obtain ⟨⟨j,l,w⟩,rfl⟩ := m
    by_cases dj : d < j
    · have left := (h.control v vp j l w hv.1).2.1 d dj v le_rfl
      have right := (k.control v vp j l w hv.2).2.1 d dj v le_rfl
      exact dv (left.trans right.symm)
    · exact (hb v vq j ((le_of_not_gt dj).trans_lt da) l w hv.1).not_ge
        ((le_max_left _ _).trans hx)
  · have dx := da.trans_le ((le_max_right _ _).trans hx)
    have left := ((h.off v vp x m).mp hv.1).2.2 d dx v le_rfl
    have right := ((k.off v vp x m).mp hv.2).2.2 d dx v le_rfl
    exact dv (left.trans right.symm)

theorem ad_top {F : Name P → Value P} (u : e.Single)
    (scan : ∀ A p, (F A).atCond p → Scan L on e A p) : AD F = ⊤ := by
  apply Value.ext
  intro p
  refine iff_of_true ?_ trivial
  rw [AD, inf_at]
  constructor
  · refine (all_at ..).mpr fun A => (imp_at ..).mpr ?_
    intro q _ h
    exact (all_at ..).mpr (scan A q h).cofinal
  · refine (all_at ..).mpr fun A => (all_at ..).mpr fun B => (imp_at ..).mpr ?_
    intro q _ h
    exact (scan A q h.1.1).bounded (scan B q h.1.2) u h.2

end OmegaAD.Forcing
