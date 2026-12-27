import SingularHistoryBranch
/-! Force the finite-history checks directly, including arbitrary Boolean
records below a condition. Pages are external indices for the ground query
relations. The actual variables of the sentence are ordinals. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Ordinal Set
variable {κ : Cardinal.{0}} {P : Type} [Preorder P]

structure Page (κ : Cardinal.{0}) where
  a : Cardinal.{0}
  inf : ℵ₀ ≤ a
  lt : a < κ
  x : Index (Order.succ a)

namespace Page
variable (i : Page κ)
abbrev width := Order.succ i.a
abbrev height := Order.succ i.width
abbrev N := Index i.height
def past := history i.inf i.x
def first (j : Page κ) := Prefix i.a i.past j.a j.past
def actual (S : Scale κ) := S.Active i.a i.past
def tree (T : Table κ) (b : Bool) : LevelTree i.height := T i.a i.inf i.lt (i.x,b)
def key (s : κ.IsSingular) : Index κ := Index.ofOrd (Index.rank (place i.inf i.x))
  ((Index.rank_lt _).trans (ord_lt_ord.mpr (succ_lt s i.lt)))
theorem little (s : κ.IsSingular) : i.width < κ := succ_lt s i.lt
theorem reflexive : i.first i := ⟨Or.inl rfl,fun _ _ => Iff.rfl⟩
theorem lower {j : Page κ} (d : i.first j) : i.width ≤ j.width :=
  d.1.elim (fun e => (congrArg Order.succ e).le) (fun t => (mark_lt.mp t.1).le)
theorem prior {j : Page κ} {S : Scale κ} (d : i.first j) (r : j.actual S) : i.actual S :=
  S.down d r
theorem sorted {j : Page κ} {S : Scale κ} (l : i.width ≤ j.width)
    (h : i.actual S) (k : j.actual S) : i.first j := by
  obtain ⟨n,e,_⟩ := id h
  obtain ⟨m,r,_⟩ := id k
  change S.Active _ _ at h k
  have bound : S.width n ≤ S.width m := by
    rw [Scale.width,Scale.width,← e,← r]
    exact l
  change Prefix i.a i.past j.a j.past
  rw [e,r]
  exact S.line (S.increasing.le_iff_le.mp bound) (e ▸ h) (r ▸ k)
end Page

def signed (v : Value P) (b : Bool) : Value P := if b then v else vᶜ
theorem signDense (v : Value P) (p : P) : ∃ q ≤ p, ∃ b, (signed v b).atCond q := by
  by_cases h : ∃ q ≤ p, v.atCond q
  · obtain ⟨q,l,d⟩ := h
    exact ⟨q,l,true,d⟩
  exact ⟨p,le_rfl,false,fun q l d => h ⟨q,l,d⟩⟩

structure Book (κ : Cardinal.{0}) (P : Type) [Preorder P] where
  bit : Index κ → Value P
  absent : Page κ → Value P
  cell : ∀ i : Page κ, i.N → i.N → Value P

def Fits {ρ : Cardinal.{0}} (L : LevelTree ρ) (k y j z : Index ρ) :=
  y ∈ L.level k ∧ (k = j → y = z) ∧ (k < j → L.pred y z)

namespace Book
variable (A : Book κ P)
def live (i : Page κ) (q : P) := ∃ k y, (A.cell i k y).atCond q
def side (s : κ.IsSingular) (i : Page κ) := signed (A.bit (i.key s))

structure Valid (s : κ.IsSingular) (T : Table κ) (p : P) : Prop where
  cofinal : ∀ d < κ, ∀ q ≤ p, ∃ r ≤ q, ∃ i : Page κ, d < i.width ∧ A.live i r
  total : ∀ (i : Page κ) (k : i.N), ∀ q ≤ p, ∃ r ≤ q,
    (A.absent i).atCond r ∨ ∃ y, (A.cell i k y).atCond r
  apart : ∀ i j, i.first j → ∀ q ≤ p, (A.absent i).atCond q → A.live j q → False
  chain : ∀ i j, ∀ q ≤ p, A.live i q → A.live j q → i.first j ∨ j.first i
  pair : ∀ i k y j z b, ∀ q ≤ p, (A.side s i b).atCond q →
    (A.cell i k y).atCond q → (A.cell i j z).atCond q → Fits (i.tree T b) k y j z

variable {A} {p q r : P} {s : κ.IsSingular} {T : Table κ} {i : Page κ} {b : Bool}
theorem down (l : r ≤ q) (d : A.live i q) : A.live i r := by
  obtain ⟨k,y,h⟩ := d
  exact ⟨k,y,(A.cell i k y).down l h⟩

def branch (v : A.Valid s T p) (l : q ≤ p) (onPage : A.live i q)
    (flag : (A.side s i b).atCond q) : BranchDecisions (i.tree T b) q where
  D k y r := r ≤ q ∧ (A.cell i k y).atCond r
  dense k r e := by
    obtain ⟨w,d,a|⟨y,u⟩⟩ := v.total i k r (e.trans l)
    · exact (v.apart i i i.reflexive w (d.trans (e.trans l)) a
        (down (d.trans e) onPage)).elim
    exact ⟨w,d,y,d.trans e,u⟩
  level := fun h => (v.pair _ _ _ _ _ _ _ (h.1.trans l)
    ((A.side s i b).down h.1 flag) h.2 h.2).1
  unique := by
    rintro k x y r t e d ⟨w,a,c⟩
    exact (v.pair _ _ _ _ _ _ w (a.trans (e.1.trans l))
      ((A.side s i b).down (a.trans e.1) flag) ((A.cell i k x).down a e.2)
      ((A.cell i k y).down c d.2)).2.1 rfl
  coherent := by
    rintro k j x y r t lt e d ⟨w,a,c⟩
    exact (v.pair _ _ _ _ _ _ w (a.trans (e.1.trans l))
      ((A.side s i b).down (a.trans e.1) flag) ((A.cell i k x).down a e.2)
      ((A.cell i j y).down c d.2)).2.2 lt

end Book
end SingularProduct.Moving
end
