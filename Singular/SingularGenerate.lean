import SingularSite
import Continuum.Packing
/-! Generation by terms with constructors for the stages. This handles
members introduced by the extra union in each hierarchy step. -/
noncomputable section
namespace Singular.Godel
open Continuum Cardinal Ordinal
variable {P : Z → Prop} {x y z b : Z}

def Stable (P : Z → Prop) := ∀ i x y, P x → P y → P (op i x y)

theorem duoStable (h : Stable P) (hx : x.Hereditarily P) (hy : y.Hereditarily P) :
    ({x,y} : Z).Hereditarily P := by
  have eq : op .pair x y = {x,y} := by
    ext z
    rw [op_mem,ZFSet.mem_pair]
    rfl
  refine ZFSet.hereditarily_iff.mpr ⟨eq ▸ h _ _ _ hx.self hy.self,?_⟩
  intro u m
  rcases ZFSet.mem_pair.mp m with rfl|rfl <;> assumption

theorem pairStable (h : Stable P) (hx : x.Hereditarily P) (hy : y.Hereditarily P) :
    (pr x y).Hereditarily P := by
  have a : ({x} : Z).Hereditarily P := by simpa using duoStable h hx hx
  exact duoStable h a (duoStable h hx hy)

theorem parts (m : (pr x y).Hereditarily P) : x.Hereditarily P ∧ y.Hereditarily P := by
  have h := m.mem (show ({x,y} : Z) ∈ pr x y by simp [pr,ZFSet.pair])
  exact ⟨h.mem (by simp),h.mem (by simp)⟩

theorem opStable (h : Stable P) (i : Op) (hx : x.Hereditarily P) (hy : y.Hereditarily P) :
    (op i x y).Hereditarily P := by
  refine ZFSet.hereditarily_iff.mpr ⟨h _ _ _ hx.self hy.self,?_⟩
  intro z m
  rw [op_mem] at m
  cases i with
  | pair => rcases m with rfl|rfl <;> assumption
  | prod =>
    obtain ⟨u,a,v,b,rfl⟩ := m
    exact pairStable h (hx.mem a) (hy.mem b)
  | rel =>
    obtain ⟨u,a,v,b,rfl,_⟩ := m
    exact pairStable h (hx.mem a) (hy.mem b)
  | diff => exact hx.mem m.1
  | cap => exact hx.mem m.1
  | union =>
    obtain ⟨u,a,b⟩ := m
    exact (hx.mem a).mem b
  | dom =>
    obtain ⟨v,a⟩ := m
    exact (parts (hx.mem a)).1
  | inv =>
    obtain ⟨u,v,a,rfl⟩ := m
    obtain ⟨b,c⟩ := parts (hx.mem a)
    exact pairStable h c b
  | swap =>
    obtain ⟨u,v,w,a,rfl⟩ := m
    obtain ⟨b,c⟩ := parts (hx.mem a)
    exact pairStable h (pairStable h (parts b).1 c) (parts b).2
  | rot =>
    obtain ⟨u,v,w,a,rfl⟩ := m
    obtain ⟨b,c⟩ := parts (hx.mem a)
    exact pairStable h (pairStable h c (parts b).1) (parts b).2

theorem byTerms (h : Stable P) (e : P ∅) (o : b.IsOrdinal)
    (st : ∀ i ∈ b, P (stage ∅ i)) (m : x ∈ stage ∅ b) : x.Hereditarily P := by
  induction b using ZFSet.inductionOn generalizing x with
  | _ b ih =>
    obtain ⟨i,k,t⟩ := stage_mem.mp m
    have y : (stage ∅ i).Hereditarily P := ZFSet.hereditarily_iff.mpr
      ⟨st _ k,fun _ j => ih i k (o.mem k) (fun a d => st a (o.mem_trans d k)) j⟩
    rcases step_mem.mp t with rfl | rfl | a | ⟨u,l,d⟩ | ⟨u,l,v,d,j,rfl⟩
    · exact ZFSet.hereditarily_iff.mpr ⟨e,fun _ a => (ZFSet.notMem_empty _ a).elim⟩
    · exact y
    · exact y.mem a
    · exact (y.mem l).mem d
    · exact opStable h j (y.mem l) (y.mem d)

theorem generate {μ : Cardinal.{0}} (h : Stable P) (e : P ∅)
    (st : ∀ i : Continuum.Index μ, P (stage ∅ (Continuum.Index.rank i).toZFSet))
    (m : x ∈ site μ) : P x := by
  refine (byTerms h e (ZFSet.isOrdinal_toZFSet _) ?_ m).self
  intro i k
  obtain ⟨a,l,rfl⟩ := mem_toZFSet_iff.mp k
  simpa only [Continuum.Index.rank_ofOrd] using st (Continuum.Index.ofOrd a l)

end Singular.Godel
end
