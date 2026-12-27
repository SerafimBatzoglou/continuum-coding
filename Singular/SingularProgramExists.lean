import SingularProgramExact
noncomputable section
namespace Singular.Ranks
open Continuum Language Godel Cardinal Ordinal
variable {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ) {δ : Z}

include inf in
theorem programExists (o : δ.IsOrdinal) (s : δ ∈ μ.ord.toZFSet) :
    ∃ H F G, Program δ ∅ H F G := by
  obtain ⟨G,k⟩ := rankExists inf o s
  have each (i : ↥δ) := pt_onto ((ZFSet.isOrdinal_toZFSet _).mem_trans i.property s)
  choose f eq using each
  let g (i : ↥δ) := listing inf (f i)
  let F := graph δ g
  have stageCert (i : ↥δ) : ∃ t, StageTest ∅ i.val (stage ∅ i.val) t :=
    (stage_test ..).mpr ⟨o.mem i.property,rfl⟩
  choose w t using stageCert
  obtain ⟨H,h,p⟩ := largeHouse (pr (ZFSet.range g) (ZFSet.range w))
  have inside (i : ↥δ) : g i ∈ H := h.down (h.fields p).1 (ZFSet.mem_range_self i)
  have proof (i : ↥δ) : w i ∈ H := h.down (h.fields p).2 (ZFSet.mem_range_self i)
  have atPt (i : I μ) (m : pt i ∈ δ) : g ⟨_,m⟩ = listing inf i :=
    congrArg (listing inf) (pt_inj (eq ⟨_,m⟩))
  have hit (i : I μ) (m : pt i ∈ δ) :
      listing inf i ∈ H ∧ pr (pt i) (listing inf i) ∈ F :=
    ⟨atPt i m ▸ inside ⟨_,m⟩,(graphAt g m _).mpr (atPt i m)⟩
  refine ⟨H,F,G,o,by simp [Num],h,k,fun i m =>
    ⟨_,inside ⟨_,m⟩,(graphAt g m _).mpr rfl⟩,?_⟩
  intro i m q d l z _ j
  obtain ⟨a,rfl⟩ := pt_onto ((ZFSet.isOrdinal_toZFSet _).mem_trans m s)
  obtain ⟨r,rfl⟩ := boundedTuple q s d
  have e : parse inf a = r :=
    (quad inf).rank.injective ((parse_eq inf a).trans (pt_inj (rankExact inf o s k _ m _ d l)).symm)
  have yz := ((graphAt g m z).mp j).symm.trans (atPt a m)
  have sz : z ∈ H := yz.symm ▸ (hit a m).1
  rw [rule inf a r e] at yz
  constructor
  · intro ready
    rw [ite_eq_left ready] at yz
    have x := hit r.2.2.1 d.2.2.1
    have y := hit r.2.2.2 d.2.2.2
    exact ⟨_,x.1,_,y.1,x.2,y.2,_,(tag_iff inf r.1 _).mpr rfl,
      (calc_iff _ h x.1 y.1 sz).mpr yz⟩
  · intro no
    rw [ite_eq_right no] at yz
    subst z
    exact ⟨_,proof ⟨_,d.2.2.1⟩,t ⟨_,d.2.2.1⟩⟩

end Singular.Ranks
end
