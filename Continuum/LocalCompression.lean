import Continuum.BooleanCompression
import Continuum.LocalCollection

/-! # Local compression under simultaneous collection -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Language Value bSet

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P] {p q : P}

/-- Include a compressed child in each decision for a slot before
collecting the representatives. Each induction step can shrink the cone. -/
theorem compress_at (inf : ℵ₀ ≤ κ) (cap : CollectsAt κ P)
    (x : Obj P) {z f : Obj P} (tr : TransitiveAt z p)
    (bound : CoveredAt κ z f p) (q : P) (qp : q ≤ p) (mem : (x ∈ᴮ z).atCond q) :
    ∃ r ≤ q, ∃ y : SmallName κ P, (x =ᴮ y.interpretation).atCond r := by
  induction x generalizing q with
  | mk I a b ih =>
    let x : Obj P := .mk I a b
    have entry (i : I) (r) (rq : r ≤ q) (h : (b i).atCond r) : (a i ∈ᴮ z).atCond r :=
      tr x _ r (rq.trans qp) ((x ∈ᴮ z).down rq mem) (entry_mem x i h)
    let S (l : Index κ) := {r : P | r ≤ q ∧ ∃ i, (b i).atCond r ∧
      (bSet.pair (a i) (slot P l) ∈ᴮ f).atCond r ∧
      ∃ y : SmallName κ P, (a i =ᴮ y.interpretation).atCond r}
    obtain ⟨r,rq,t,sub,size,hit⟩ := cap.select inf (mk_ord_toType _).le S q
    let B := Σ l, ↥(t l)
    let d := fun j : B => j.2.val
    have ok (j : B) : d j ∈ S j.1 := sub _ j.2.property
    choose i on lab y ey using fun j : B => (ok j).2
    refine ⟨r,rq,.node B size d y,?_⟩
    rw [interpretation,bSet.bv_eq,inf_at,all_at,all_at]
    constructor
    · intro k
      apply (imp_at ..).mpr
      intro u ur bk
      apply (exists_at d (fun j => (a k =ᴮ (y j).interpretation)) u).mpr
      intro s su
      have uq := ur.trans rq
      obtain ⟨v,vs,l,g⟩ := bound.1 _ u (uq.trans qp) (entry k _ uq bk) s su
      have vq := vs.trans (su.trans uq)
      obtain ⟨o,ov,w,e⟩ := ih k v (vq.trans qp) (entry k _ vq ((b k).down (vs.trans su) bk))
      have ou := ov.trans (vs.trans su)
      obtain ⟨t,ht,c,co,ct⟩ := hit l o (ou.trans ur)
        ⟨ov.trans vq,k,(b k).down ou bk,Value.down _ ov g,w,e⟩
      let j : B := ⟨l,t,ht⟩
      have cq := co.trans (ou.trans uq)
      have h := bound.2 (a k) (a (i j)) l c (cq.trans qp)
        (entry k _ cq ((b k).down (co.trans ou) bk))
        (entry _ _ cq ((b (i j)).down ct (on j)))
        (Value.down _ (co.trans ov) g) (Value.down _ ct (lab j))
      exact ⟨c,co.trans (ov.trans vs),j,ct,eq_trans h (Value.down _ ct (ey j))⟩
    · intro j
      apply (joint_at ..).mpr
      intro t _ td
      rw [some_at]
      exact fun s st => ⟨s,le_rfl,i j,(b (i j)).down (st.trans td) (on j),
        Value.down _ (st.trans td) (ey j)⟩

theorem domain_at (inf : ℵ₀ ≤ κ) (cap : CollectsAt κ P) (x : Obj P)
    (h : HereditaryAt κ x p) : (x ∈ᴮ domain κ P).atCond p := by
  apply (family_mem ..).mpr
  intro q qp
  obtain ⟨r,rq,z,f,g,t,c⟩ := h q qp
  obtain ⟨s,k,a,eq⟩ := compress_at inf cap x t c r le_rfl g
  obtain ⟨b,hb⟩ := represent a
  exact ⟨s,k.trans rq,b,eq_trans eq ((same_value ..).mpr (hb s))⟩

theorem compress_local (inf : ℵ₀ ≤ κ) (cap : Collects κ P)
    (x : Obj P) {z f : Obj P} (tr : TransitiveAt z p)
    (bound : CoveredAt κ z f p) (q : P) (qp : q ≤ p) (mem : (x ∈ᴮ z).atCond q) :
    ∃ r ≤ q, ∃ y : SmallName κ P, (x =ᴮ y.interpretation).atCond r :=
  compress_at inf (cap.here inf) x tr bound q qp mem

theorem domain_local (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (x : Obj P)
    (h : HereditaryAt κ x p) : (x ∈ᴮ domain κ P).atCond p :=
  domain_at inf (cap.here inf) x h

end Continuum.SmallName
end
