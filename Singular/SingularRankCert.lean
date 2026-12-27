import SingularRanking
noncomputable section
namespace Singular.Ranks
open Continuum Cardinal Ordinal Godel Syntax

variable {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ) {δ : Z}

def graph (δ : Z) (f : ↥δ → Z) :=
  ZFSet.range fun j : ↥δ => pr j.val (f j)

theorem graphAt (f : ↥δ → Z) {i : Z} (m : i ∈ δ) (y : Z) :
    pr i y ∈ graph δ f ↔ f ⟨i,m⟩ = y := by
  rw [graph,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨u,h⟩,e⟩
    obtain ⟨rfl,b⟩ := ZFSet.pair_inj.mp e
    exact b
  · rintro rfl
    exact ⟨⟨_,m⟩,rfl⟩

def columns (δ : Z) (f : ↥δ → Q) : Q :=
  ⟨graph δ (fun i => (f i).a),graph δ (fun i => (f i).b),
   graph δ (fun i => (f i).x),graph δ (fun i => (f i).y)⟩

theorem columnsAt (f : ↥δ → Q) {i : Z} (m : i ∈ δ) (q : Q) :
    Line (columns δ f) i q ↔ f ⟨i,m⟩ = q := by
  cases q
  generalize e : f ⟨i,m⟩ = q
  cases q
  simp only [Line,columns,graphAt _ m,e,Q.mk.injEq]

include inf in
theorem rankExists (o : δ.IsOrdinal) (s : δ ∈ μ.ord.toZFSet) :
    ∃ G, Ranking δ G := by
  have each (i : ↥δ) := pt_onto ((ZFSet.isOrdinal_toZFSet _).mem_trans i.property s)
  choose f eq using each
  let g (j : ↥δ) := parse inf (f j)
  have val (j : ↥δ) : pt ((quad inf).rank (g j)) = j.val := by
    unfold g
    rw [parse_eq,eq]
  let F := put ∘ g
  refine ⟨columns δ F,?_,?_⟩
  · intro i m
    refine ⟨F ⟨i,m⟩,indexMember inf o ?_,(columnsAt _ m _).mpr rfl⟩
    rw [val]
    exact m
  · intro i m t _ k q b
    obtain rfl := (columnsAt _ m _).mp k
    obtain ⟨x,rfl⟩ := boundedTuple q s b
    let j : ↥δ := ⟨i,m⟩
    change Earlier (put x) (put (g j)) ↔ _
    rw [earlier_pt inf,← pt_lt,val]
    constructor
    · intro l
      let r : ↥δ := ⟨_,o.mem_trans l m⟩
      have e : (quad inf).rank (g r) = (quad inf).rank x := pt_inj (val r)
      exact ⟨_,l,(columnsAt F r.property _).mpr (congrArg put ((quad inf).rank.injective e))⟩
    · rintro ⟨u,l,h⟩
      have d := o.mem_trans l m
      obtain rfl := put_inj ((columnsAt F d _).mp h)
      rw [val]
      exact l

end Singular.Ranks
end
