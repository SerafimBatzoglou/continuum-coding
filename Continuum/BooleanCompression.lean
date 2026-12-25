import Continuum.AntichainBound
import Continuum.BooleanCover
import Flypitch4.Zfc

/-! # Compressing arbitrary Boolean names inside a small transitive cover -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

theorem compress_obj (inf : ℵ₀ ≤ κ) (cap : AntichainBound κ P)
    (x : Obj P) {z f : Obj P} {p : P} (tr : TransitiveAt z p)
    (bound : CoveredAt κ z f p) (q : P) (qp : q ≤ p) (mem : (x ∈ᴮ z).atCond q) :
    ∃ y : SmallName κ P, (x =ᴮ y.interpretation).atCond q := by
  induction x generalizing q with
  | mk I a b ih =>
    let x : Obj P := .mk I a b
    have entry (i : I) (r) (rq : r ≤ q) (h : (b i).atCond r) : (a i ∈ᴮ z).atCond r :=
      tr x _ r (rq.trans qp) ((x ∈ᴮ z).down rq mem) (entry_mem x i h)
    let S (l : Index κ) := {r : P | r ≤ q ∧ ∃ i, (b i).atCond r ∧
      (bSet.pair (a i) (slot P l) ∈ᴮ f).atCond r}
    choose t sub anti maximal using fun l => antichain (S l)
    let B := Σ l, ↥(t l)
    have size : #B ≤ κ := by
      rw [mk_sigma]
      apply (sum_le_mk_mul_iSup _).trans
      rw [mk_ord_toType]
      apply (mul_le_mul' (le_refl _) _).trans_eq (mul_eq_self inf)
      exact ciSup_le' fun l => cap _ (anti l)
    let d : B → P := fun j => j.2.val
    have ok (j : B) : d j ∈ S j.1 := sub _ j.2.property
    choose i on lab using fun j : B => (ok j).2
    choose y ey using fun j : B => ih (i j) (d j) ((ok j).1.trans qp)
      (entry _ _ (ok j).1 (on j))
    refine ⟨.node B size d y,?_⟩
    rw [interpretation,bSet.bv_eq,inf_at,all_at,all_at]
    constructor
    · intro k
      apply (imp_at ..).mpr
      intro r rq bk
      apply (exists_at d (fun j => (a k =ᴮ (y j).interpretation)) r).mpr
      intro s sr
      obtain ⟨v,vs,l,hit⟩ := bound.1 _ r (rq.trans qp) (entry k _ rq bk) s sr
      have vq := vs.trans (sr.trans rq)
      have vS : v ∈ S l := ⟨vq,k,(b k).down (vs.trans sr) bk,hit⟩
      obtain ⟨w,hw,u,uv,uw⟩ := maximal l v vS
      let j : B := ⟨l,w,hw⟩
      have uq := uv.trans vq
      have h := bound.2 (a k) (a (i j)) l u (uq.trans qp)
        (entry k _ uq ((b k).down (uv.trans (vs.trans sr)) bk))
        (entry _ _ uq ((b (i j)).down uw (on j)))
        ((bSet.pair (a k) (slot P l) ∈ᴮ f).down uv hit)
        ((bSet.pair (a (i j)) (slot P l) ∈ᴮ f).down uw (lab j))
      exact ⟨u,uv.trans vs,j,uw,eq_trans h ((a (i j) =ᴮ (y j).interpretation).down uw (ey j))⟩
    · intro j
      apply (joint_at ..).mpr
      intro r _ rd
      rw [some_at]
      exact fun s sr => ⟨s,le_rfl,i j,(b (i j)).down (sr.trans rd) (on j),
        (a (i j) =ᴮ (y j).interpretation).down (sr.trans rd) (ey j)⟩

theorem domain_of_cover (inf : ℵ₀ ≤ κ) (cap : AntichainBound κ P) (x : Obj P)
    (h : HereditaryAt κ x p) : (x ∈ᴮ domain κ P).atCond p := by
  apply (family_mem ..).mpr
  intro q qp
  obtain ⟨r,rq,z,f,g,t,c⟩ := h q qp
  obtain ⟨a,eq⟩ := compress_obj inf cap x t c r le_rfl g
  obtain ⟨b,hb⟩ := represent a
  exact ⟨r,rq,b,eq_trans eq ((same_value ..).mpr (hb r))⟩

end Continuum.SmallName
end
