import SingularBefore
noncomputable section
namespace Singular.Ranks
open Continuum Cardinal Ordinal Godel Syntax

/-- Each represented point sees precisely the earlier tuples via the
indices below its index. We need no separate functionality axiom. -/
def RankAt (δ : Z) (G : Q) (i : Z) (r : Q) :=
  All δ fun q => Earlier q r ↔ ∃ j ∈ i, Line G j q

def Ranking (δ : Z) (G : Q) :=
  (∀ i ∈ δ, SomeQ δ (Line G i)) ∧
    ∀ i ∈ δ, All δ fun r => Line G i r → RankAt δ G i r

variable {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ) {δ : Z} {G : Q}

theorem boundedTuple (r : Q) (s : δ ∈ μ.ord.toZFSet) (d : Below r δ) :
    ∃ q : Four μ, put q = r := by
  have l : δ ⊆ μ.ord.toZFSet := fun _ k => (ZFSet.isOrdinal_toZFSet _).mem_trans k s
  obtain ⟨a,A⟩ := pt_onto (l d.1)
  obtain ⟨b,B⟩ := pt_onto (l d.2.1)
  obtain ⟨x,X⟩ := pt_onto (l d.2.2.1)
  obtain ⟨y,Y⟩ := pt_onto (l d.2.2.2)
  exact ⟨(a,b,x,y),by simp [put,A,B,X,Y]⟩

theorem lower {q r : Four μ} (h : (quad inf).rank q < (quad inf).rank r)
    (o : δ.IsOrdinal) (d : Below (put r) δ) : Below (put q) δ := by
  have k : pt ((quad inf).peak r) ∈ δ := by
    have mx (x y : I μ) (m : pt x ∈ δ) (n : pt y ∈ δ) : pt (max x y) ∈ δ := by
      rcases le_total x y with h|h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    exact mx _ _ d.1 (mx _ _ d.2.1 (mx _ _ d.2.2.1 d.2.2.2))
  have l := (quad inf).predecessor_bounded ((strict inf).mp h)
  have down (x : I μ) (le : x ≤ (quad inf).peak r) : pt x ∈ δ :=
    le.eq_or_lt.elim (fun e => e.symm ▸ k) fun e => o.mem_trans (pt_lt.mpr e) k
  change max q.1 (max q.2.1 (max q.2.2.1 q.2.2.2)) ≤ _ at l
  simp only [max_le_iff] at l
  exact ⟨down _ l.1,down _ l.2.1,down _ l.2.2.1,down _ l.2.2.2⟩

theorem indexMember {q : Four μ} (o : δ.IsOrdinal) (m : pt ((quad inf).rank q) ∈ δ) :
    Below (put q) δ := by
  have l := peak_le inf q
  have down (x : I μ) (le : x ≤ (quad inf).rank q) : pt x ∈ δ :=
    le.eq_or_lt.elim (fun e => e.symm ▸ m) fun e => o.mem_trans (pt_lt.mpr e) m
  change max q.1 (max q.2.1 (max q.2.2.1 q.2.2.2)) ≤ _ at l
  simp only [max_le_iff] at l
  exact ⟨down _ l.1,down _ l.2.1,down _ l.2.2.1,down _ l.2.2.2⟩

theorem rankExact (o : δ.IsOrdinal) (s : δ ∈ μ.ord.toZFSet) (h : Ranking δ G)
    (i : Z) (m : i ∈ δ) (r : Four μ) (d : Below (put r) δ) (l : Line G i (put r)) :
    pt ((quad inf).rank r) = i := by
  induction i using ZFSet.inductionOn generalizing r with
  | _ i ih =>
    have a := h.2 i m _ d l
    apply ZFSet.ext
    intro j
    constructor
    · intro k
      obtain ⟨u,rfl⟩ := pt_onto ((ZFSet.isOrdinal_toZFSet _).mem_trans k (pt_in _))
      let q := parse inf u
      have e : (quad inf).rank q = u := parse_eq inf u
      have lt : (quad inf).rank q < (quad inf).rank r := e.symm ▸ pt_lt.mp k
      have b := lower inf lt o d
      obtain ⟨x,f,g⟩ := (a _ b).mp ((earlier_pt inf q r).mpr lt)
      rw [← e,ih x f (o.mem_trans f m) q b g]
      exact f
    · intro k
      have j' := o.mem_trans k m
      obtain ⟨t,b,c⟩ := h.1 j j'
      obtain ⟨q,rfl⟩ := boundedTuple t s b
      have lt := (earlier_pt inf q r).mp ((a _ b).mpr ⟨_,k,c⟩)
      rw [← ih j k j' q b c]
      exact pt_lt.mpr lt

theorem rankLine (o : δ.IsOrdinal) (s : δ ∈ μ.ord.toZFSet) (h : Ranking δ G)
    (i : Z) (m : i ∈ δ) (r : Four μ) (d : Below (put r) δ) :
    Line G i (put r) ↔ pt ((quad inf).rank r) = i := by
  refine ⟨rankExact inf o s h i m r d,fun e => ?_⟩
  obtain ⟨t,b,c⟩ := h.1 i m
  obtain ⟨q,rfl⟩ := boundedTuple t s b
  obtain rfl := (quad inf).rank.injective (pt_inj (e.trans (rankExact inf o s h i m q b c).symm))
  exact c

end Singular.Ranks
end
