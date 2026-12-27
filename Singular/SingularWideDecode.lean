import SingularWidePage
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks
open SingularProduct.Moving (Page mark mark_lt mark_inj history place Prefix Agree)
variable {κ : Cardinal.{0}} {M t x r : Z}

def Decode (M t x H u : Z) :=
  ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, u ∈ t ∧ RanksTo M x ⟨a,u,b,c⟩ ∧ Ranks.Gives M a H

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e : W → Z}
theorem synDecode (i : Term v a) (j : Term v b) (k : Term v c) (l : Term v d)
    (m : Term v e) : Built v (fun w => Decode (a w) (b w) (c w) (d w) (e w)) := by
  unfold Decode
  repeat' first | apply synRanksTo | apply synGives | quadStep

variable {μ : Cardinal.{0}} {H u : Z}
theorem subsite (l : Local κ M) (hi : ℵ₀ < μ) (le : μ ≤ κ) : site μ ⊆ M :=
  fun _ h => (l.domain _).mpr (Height.mono le ((site_eq hi).mp h).2)

theorem localSmall (L : Singular.LocalGround κ) (hi : ℵ₀ < μ) (le : μ ≤ κ) : Local μ (site μ) :=
  ⟨hi,fun x => (site_eq hi).trans ⟨And.right,fun h => ⟨L.below le x h,h⟩⟩⟩

theorem subGives {N : Z} (h : N ⊆ M) (b : Ranks.Gives N x H) : Ranks.Gives M x H :=
  ⟨b.choose,h b.choose_spec.1,b.choose_spec.2⟩
theorem subRanks {N : Z} (h : N ⊆ M) {q : Ranks.Q} (b : RanksTo N x q) :
    RanksTo M x q := ⟨b.choose,h b.choose_spec.1,b.choose_spec.2⟩

def promote (lt : μ ≤ κ) (i : I μ) : I κ :=
  Continuum.Index.ofOrd _ ((Continuum.Index.rank_lt i).trans_le (ord_le_ord.mpr lt))
theorem promoted (lt : μ ≤ κ) (i : I μ) : pt (promote lt i) = pt i := by
  simp only [promote,pt,Continuum.Index.rank_ofOrd]

theorem decode_iff (l : Local κ M) (L : Singular.LocalGround κ)
    (hi : ℵ₀ < μ) (le : μ ≤ κ) (i : I μ) :
    Decode M μ.ord.toZFSet (pt i) H u ↔
      H = listing hi.le (parse hi.le i).1 ∧ u = pt (parse hi.le i).2.1 := by
  let m := localSmall L hi le
  let q := parse hi.le i
  have sub := subsite l hi le
  have good : RanksTo M (pt i) (put q) :=
    subRanks sub ((ranksTo m i q).mpr (parse_eq hi.le i))
  have lab : Ranks.Gives M (pt q.1) (listing hi.le q.1) :=
    subGives sub ((gives m q.1 _).mpr rfl)
  let f : Four μ → Four κ := fun a =>
    (promote le a.1,promote le a.2.1,promote le a.2.2.1,promote le a.2.2.2)
  have eq (a) : put (f a) = put a := by simp only [f,put,promoted]
  constructor
  · rintro ⟨a,j,b,k,c,d,w,t,h⟩
    obtain ⟨A,rfl⟩ := pt_onto j
    obtain ⟨B,rfl⟩ := pt_onto k
    obtain ⟨C,rfl⟩ := pt_onto d
    obtain ⟨U,rfl⟩ := pt_onto w
    let a : Four μ := (A,U,B,C)
    change RanksTo M (pt i) (put a) at t
    rw [← eq a,← promoted le i,ranksTo l] at t
    rw [← eq q,← promoted le i,ranksTo l] at good
    have matchQ := (quad l.big.le).rank.injective (t.trans good.symm)
    have copy : put a = put q := (eq a).symm.trans ((congrArg put matchQ).trans (eq q))
    have one : pt A = pt q.1 := congrArg Ranks.Q.a copy
    have two : pt U = pt q.2.1 := congrArg Ranks.Q.b copy
    rw [one,← promoted le q.1,gives l] at h
    rw [← promoted le q.1,gives l] at lab
    exact ⟨h.trans lab.symm,two⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,pt_in q.1,_,pt_in q.2.2.1,_,pt_in q.2.2.2,pt_in q.2.1,good,lab⟩

theorem pageDecode (l : Local κ M) (L : Singular.LocalGround κ) (s : κ.IsSingular) (i : Page κ) :
    Decode M (mark i.a) (pt i.x) H u ↔ H = i.past ∧ u = pt (i.key s) := by
  have e : pt (i.key s) = pt (place i.inf i.x) := by
    simp only [Page.key,pt,Continuum.Index.rank_ofOrd]
  rw [e]
  exact decode_iff l L (i.inf.trans_lt (Order.lt_succ _)) (i.little s).le i.x

theorem pastMem (l : Local κ M) (s : κ.IsSingular) (i : Page κ) : i.past ∈ M := by
  have hi := i.inf.trans_lt (Order.lt_succ _)
  apply subsite l hi (i.little s).le
  exact (Ranks.list_iff hi.le _).mp ⟨_,rfl⟩

end Singular.Wide
end
