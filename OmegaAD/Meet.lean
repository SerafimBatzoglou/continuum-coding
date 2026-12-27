import OmegaAD.Bundle

/-! Explicit elementary closure requirements, and the ground meeting
lemma. The closure of an arbitrary model uses existential witnesses.
The function gain is only used to build a closed trace. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum OmegaAD.Tree Set
variable {T : Ground} {δ : I} {X R : Type} [Preorder R]

def gain (p : Cond T) (a : I) (s : Caps ℕ) : Cond T := by
  classical
  exact if h : p.ht ≤ a ∧ s.Finite ∧ Room (p.value a) s then
    (reaches T a p h.1 a le_rfl s h.2.1 h.2.2).choose else p

structure Core (T : Ground) where
  cut : I
  limit : cut ∈ limits
  pts : Set (Cond T)
  small : pts.Countable
  low : ∀ p ∈ pts, p.ht < cut
  closed : ∀ p ∈ pts, ∀ a < cut, ∀ s, Set.Finite s →
    p.ht ≤ a → Room (p.value a) s → ∃ q ∈ pts, q ≤ p ∧ q.ht = a ∧ Room (q.value a) s

namespace Core
variable (M : Core T)

def Reads (U : Request T R) (K : Side R) : Prop :=
  ∃ G : U.Guide K, ∀ p ∈ M.pts,
    (∀ v, G.cutoff p v < M.cut) ∧
    (∀ a < M.cut, ∀ w, G.bound p a w < M.cut ∧ (G.pool p a w).val ⊆ M.pts)

theorem raise_in (B : Bundle T M.cut X) {p : Cond T} (m : p ∈ M.pts)
    {a} (l : p.ht ≤ a) (g : a < M.cut) {s} (k : Set.Finite s) (h : Room (B.cost p) s) :
    ∃ q ∈ M.pts, q ≤ p ∧ q.ht = a ∧ Room (B.cost q) s := by
  let t := B.project a s
  have b : p.ht ≤ a ∧ t.Finite ∧ Room (p.value a) t := ⟨l,k.image _,(B.room l g).mpr h⟩
  obtain ⟨q,n,e,z,w⟩ := M.closed p m a g t b.2.1 l b.2.2
  exact ⟨q,n,e,z,(B.room z.le g).mp w⟩

theorem meeting [Nonempty X] (B : Bundle T M.cut X)
    {U : Request T R} {K : Side R} (cl : M.Reads U K)
    {p : Cond T} (m : p ∈ M.pts) {s} (h : Legal (B.cost p) s)
    {r} (hi : K.high r M.cut) :
    ∃ q ∈ M.pts, q ≤ p ∧ U.hit q r ∧ Room (B.cost q) s := by
  obtain ⟨G,closed⟩ := cl
  obtain ⟨w,pos,inj,up,back⟩ := cap_word h
  obtain ⟨a,l,pa,split⟩ := B.split inj _ (M.low p m)
  let t := range (fun i => (w.node i,w.price i))
  have h' : Room (B.cost p) t := by
    rintro _ ⟨i,rfl⟩
    exact up i
  obtain ⟨q,n,e,z,y⟩ := M.raise_in B m pa l (finite_range _) h'
  let v := Word.map (B.proj q.ht) w
  have vv : Request.Valid q v := by
    refine ⟨pos,?_,fun i => y _ (mem_range_self i)⟩
    change Function.Injective (B.proj q.ht ∘ w.node)
    rwa [z]
  let b := inc (max q.ht (G.cutoff q v))
  have gap : max q.ht (G.cutoff q v) < b := inc_higher _
  have qb := (le_max_left ..).trans_lt gap
  have late := (le_max_right ..).trans_lt gap
  have low : b < M.cut := M.limit.2 _ (max_lt (M.low _ n) ((closed q n).1 v))
  let u := Word.map (B.proj b) w
  have leg : u.Legal b := fun i => B.legal b low _
  have base : Word.map (T.anc q.ht b) u = v :=
    Word.map_congr (w := w) (f := T.anc q.ht b ∘ B.proj b) (fun i => B.follows _ _ qb.le low _)
  obtain ⟨lt,sub⟩ := (closed q n).2 b low u
  obtain ⟨x,i,j,k,d,f⟩ := G.reads q v vv b late u leg base _ lt r hi
  exact ⟨x,sub i,j.trans e,f,back _ (fun t => (B.value k low _).symm.trans_lt (d t))⟩

end Core
end OmegaAD.Spec
