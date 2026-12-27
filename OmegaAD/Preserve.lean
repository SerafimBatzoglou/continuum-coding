import OmegaAD.BooleanSeparation
import ClubProof
import Continuum.PreparationArithmetic

/-! Ground stationarity and a bound on all Boolean names. -/
noncomputable section
namespace OmegaAD.Forcing
open Cardinal Set Continuum Value StationaryName ClubProof Preparation
variable {P : Type} [Preorder P] {p : P} {A : Name P}

def Preserves (P : Type) [Preorder P] : Prop :=
  ∀ S : Bits, Stationary S → ∀ p : P, StationaryAt (check P S) p

theorem ground_club (cc : ChainCondition ℵ₁ P) (h : ClubAt A p) :
    ∃ S : Bits, IsClub S ∧ ∀ i ∈ S, (A i).atCond p := by
  let _ := regular_mu.no_max
  have bound (u : I) : ∃ b : I, ∀ q ≤ p, ∀ v, First A u v q → v < b := by
    let V : Bits := {v | ∃ q ≤ p, First A u v q}
    choose q _ hq using fun v : V => v.property
    have sm : #V < ℵ₁ := by
      by_contra! big
      obtain ⟨i,j,n,hij⟩ := cc.many q big
      exact n (Subtype.ext (first_unique (hq i) (hq j) hij))
    obtain ⟨b,hb⟩ := smallBound sm (fun x : V => x.val)
    exact ⟨b,fun r l v hv => hb ⟨v,r,l,hv⟩⟩
  choose f hf using bound
  obtain ⟨o⟩ := Index.nonempty (ρ := ℵ₁) aleph0_lt_aleph_one.le
  refine ⟨_,(regular_mu.closed_points f).inter_Ioi o,?_⟩
  rintro i ⟨cut,oi⟩
  have approx (u : I) (ui : u < i) : (⨆ v : Ioo u i, A v.val).atCond p := by
    apply (some_at ..).mpr
    intro q qp
    obtain ⟨r,rq,v,hv⟩ := decide_first regular_mu h u q qp
    have vi := (hf u r (rq.trans qp) v hv).trans (cut u ui)
    exact ⟨r,rq,⟨v,hv.1,vi⟩,hv.2.1⟩
  refine h.2 p le_rfl i ((some_at ..).mpr ?_) approx
  intro q qp
  obtain ⟨r,rq,v,hv⟩ := (some_at ..).mp (approx o oi) q qp
  exact ⟨r,rq,⟨v.val,v.property.2⟩,hv⟩

theorem preserves_cc (cc : ChainCondition ℵ₁ P) : Preserves P := by
  intro S h p q _ c hc
  obtain ⟨D,hd,w⟩ := ground_club cc hc
  obtain ⟨i,hi,si⟩ := h D hd
  exact (some_at ..).mpr fun r l => ⟨r,le_rfl,i,si,(c i).down l (w i hi)⟩

abbrev Lambda : Cardinal.{0} := 2 ^ ℵ₁

theorem lambda_pow : Lambda ^ ℵ₁ = Lambda := by
  unfold Lambda
  rw [← power_mul,mul_eq_self aleph0_lt_aleph_one.le]

theorem count_names (cc : ChainCondition (Order.succ ℵ₁) P) (size : DenseSize Lambda P) :
    #(Name P) ≤ Lambda := by
  obtain ⟨d,sz,dense⟩ := size
  choose t sub anti pred using fun v : Value P => antichain {p ∈ d | v.atCond p}
  let f (v : Value P) : {s : Set P // s ⊆ d ∧ #s ≤ ℵ₁} :=
    ⟨t v,fun _ m => (sub v m).1,Order.lt_succ_iff.mp (cc.thin (anti v))⟩
  have le (v w : Value P) (e : f v = f w) : v ≤ w := by
    intro p hp
    apply w.regular
    intro q l
    obtain ⟨r,m,k⟩ := dense q
    obtain ⟨s,hs,z,u,b⟩ := pred v r ⟨m,v.down (k.trans l) hp⟩
    have hs' : s ∈ t w := (show t v = t w from congrArg Subtype.val e) ▸ hs
    exact ⟨z,u.trans k,w.down b (sub w hs').2⟩
  have inj : Function.Injective f := fun _ _ e => le_antisymm (le _ _ e) (le _ _ e.symm)
  have inf : ℵ₀ ≤ Lambda := aleph0_lt_aleph_one.le.trans (cantor _).le
  have n := (mk_le_of_injective inj).trans ((mk_bounded_subset_le d ℵ₁).trans
    ((power_le_power_right (max_le sz inf)).trans_eq lambda_pow))
  rw [Name,mk_arrow,lift_id,lift_id,show #I = ℵ₁ from mk_ord_toType _]
  exact (power_le_power_right n).trans_eq lambda_pow

theorem enumerate (cc : ChainCondition (Order.succ ℵ₁) P) (size : DenseSize Lambda P) :
    Enumerates P ℵ₁ Lambda := Enumerates.nice (count_names cc size)
end OmegaAD.Forcing
