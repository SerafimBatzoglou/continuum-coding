import SingularProgram
noncomputable section
namespace Singular.Ranks
open Continuum Language Godel Cardinal Ordinal
variable {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ) {δ e H F : Z} {G : Q}
theorem ready_iff (i : I μ) (q : Four μ) :
    Ready (pt i) (put q) ↔
      q.2.2.1 < i ∧ q.2.2.2 < i ∧ q.1 ≠ Packing.nat inf 10 := by
  simp only [Ready,put,pt_lt,Num,← pt_nat inf,pt_inj.eq_iff,ne_eq]

open scoped Classical in
theorem rule (i : I μ) (q : Four μ) (v : parse inf i = q) :
    listing inf i = if Ready (pt i) (put q) then
      op (readOp inf q.1) (listing inf q.2.2.1) (listing inf q.2.2.2)
    else stage ∅ (pt q.2.2.1) := by
  rw [unfoldListing,run]
  simp only [v,dite_eq_ite,ready_iff inf]

theorem programExact (s : δ ∈ μ.ord.toZFSet) (p : Program δ e H F G)
    (i : I μ) (m : pt i ∈ δ) (z : Z) (inH : z ∈ H) (hit : pr (pt i) z ∈ F) :
    z = listing inf i := by
  obtain ⟨o,rfl,h,b,d⟩ := p
  induction i using WellFoundedLT.induction generalizing z with
  | ind i ih =>
    let q := parse inf i
    have u : (quad inf).rank q = i := parse_eq inf i
    have r : Below (put q) δ := indexMember inf o (by rw [u]; exact m)
    have l := (rankLine inf o s b _ m q r).mpr (congrArg pt u)
    have k := d.2 _ m _ r l _ inH hit
    rw [rule inf i q rfl]
    split
    · rename_i t
      obtain ⟨a,g,c,n,j,w,v,f,act⟩ := k.1 t
      have y := (ready_iff inf i q).mp t
      rw [← (tag_iff inf q.1 v).mp f] at act
      exact ((calc_iff _ h g n inH).mp act).trans
        (congrArg₂ (op _) (ih _ y.1 r.2.2.1 _ g j) (ih _ y.2.1 r.2.2.2 _ n w))
    · rename_i t
      obtain ⟨a,_,k⟩ := k.2 t
      have E : Num 0 = ∅ := by simp [Num]
      rw [E] at k
      exact ((stage_test ..).mp ⟨a,k⟩).2

theorem programOnto (s : δ ∈ μ.ord.toZFSet) (p : Program δ e H F G)
    (i : I μ) (m : pt i ∈ δ) :
    listing inf i ∈ H ∧ pr (pt i) (listing inf i) ∈ F := by
  obtain ⟨z,b,h⟩ := p.2.2.2.2.1 _ m
  obtain rfl := programExact inf s p i m z b h
  exact ⟨b,h⟩

end Singular.Ranks
end
