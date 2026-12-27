import OmegaAD.SegmentPred

/-! Use an arbitrary old normal tree for the levels above the
decided segment. Only levels through d will be used again. -/
noncomputable section
namespace OmegaAD.CS.Segment
open Continuum OmegaAD.Tree OmegaAD.Pattern
variable {d a b c : I} {x y z : ℕ} (S : Segment d) (U : Ground)

theorem maps (h : nat 0 < a) (l : a ≤ b) (x : ℕ) :
    ∃ y, S.route U a b y = x := by
  by_cases k : d < a
  · rcases l.eq_or_lt with rfl|l
    · exact ⟨x,by simp [route,k]⟩
    obtain ⟨y,m⟩ := U.extend l (label h x)
    exact ⟨y,by rw [route,ite_eq_left k,U.anc_of m]⟩
  by_cases w : d < b
  · obtain ⟨z,g⟩ := S.onto le_rfl (le_of_not_gt k) (label h x)
    obtain ⟨y,m⟩ := U.extend w (label (h.trans_le (le_of_not_gt k)) z)
    exact ⟨y,by rw [route,ite_eq_right k,ite_eq_left w,U.anc_of m,g]⟩
  simpa only [route,ite_eq_right k,ite_eq_right w] using
    S.onto (le_of_not_gt w) l (label h x)

theorem children (h : nat 0 < a) (x n : ℕ) :
    ∃ y > n, S.route U a (inc a) y = x := by
  rcases lt_trichotomy a d with k|rfl|k
  · obtain ⟨y,l,m⟩ := S.split (inc_le.mpr k) (label h x) n
    exact ⟨y,l,by rw [route,ite_eq_right k.asymm,ite_eq_right (not_lt.mpr (inc_le.mpr k)),
      S.of_edge (inc_le.mpr k) m]⟩
  · obtain ⟨y,l,m⟩ := U.split (label h x) n
    exact ⟨y,l,by simp [route,inc_higher,U.anc_of m]⟩
  · obtain ⟨y,l,m⟩ := U.split (label h x) n
    exact ⟨y,l,by rw [route,ite_eq_left k,U.anc_of m]⟩

theorem diverge (g : nat 0 < d) (h : c ∈ limits) (w : x ≠ y) :
    ∃ a, nat 0 < a ∧ a < c ∧ S.route U a c x ≠ S.route U a c y := by
  by_cases k : d < c
  · obtain ⟨a,l,m⟩ := U.separate h w
    let b := max (inc d) a
    have t : b < c := max_lt (h.2 _ k) l
    have s : d < b := (inc_higher d).trans_le (le_max_left ..)
    have r : a ≤ b := le_max_right ..
    refine ⟨b,g.trans s,t,?_⟩
    rw [route,route,ite_eq_left s,ite_eq_left s]
    intro e
    apply m
    rw [← U.anc_comp r t.le (label h.1 x),e,U.anc_comp r t.le (label h.1 y)]
  obtain ⟨a,j,l,m⟩ := S.diff (le_of_not_gt k) h w
  exact ⟨a,j,l,by simpa [route,k,not_lt.mpr (l.le.trans (le_of_not_gt k))] using m⟩

def seed (g : nat 0 < d) : Tail.Seed (nat 0) where
  pred := S.route U
  self := by
    intro a _ x
    by_cases k : d < a <;> simp [route,k]
  comp := S.route_comp U
  onto := S.maps U
  split := S.children U
  unique := fun _ l _ _ => S.diverge U g l

def graft (g : nat 0 < d) := Tail.rooted (S.seed U g)

theorem agrees (g : nat 0 < d) (l : b ≤ d) :
    (S.graft U g).below a x b y ↔ S.edge a x b y := by
  change (a < b ∧ x = if a = nat 0 then 0 else S.route U a b y) ↔ _
  constructor
  · rintro ⟨k,rfl⟩
    have h := S.below l k (label ((zero_le _).trans_lt k) y)
    by_cases u : a = nat 0
    · rw [ite_eq_left u,← (S.typed l h).2.1 u]
      exact h
    rw [ite_eq_right u,route,ite_eq_right (not_lt.mpr (k.le.trans l)),ite_eq_right (not_lt.mpr l)]
    exact h
  intro h
  obtain ⟨k,m,_⟩ := S.typed l h
  refine ⟨k,?_⟩
  by_cases u : a = nat 0
  · rw [ite_eq_left u]
    exact m u
  rw [ite_eq_right u,route,ite_eq_right (not_lt.mpr (k.le.trans l)),ite_eq_right (not_lt.mpr l)]
  exact (S.of_edge l h).symm

end OmegaAD.CS.Segment
