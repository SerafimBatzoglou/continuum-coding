import SingularLocalInput
/-! A label is one ordinal, decoded into a position and a possible set of
earlier widths. Repeated descriptions are independent labels. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Ordinal Singular.Godel Singular.Ranks
variable {κ a b : Cardinal.{0}} {s t : Z}
def mark (a : Cardinal.{0}) := (Order.succ a).ord.toZFSet
theorem mark_lt : mark a ∈ mark b ↔ Order.succ a < Order.succ b :=
  toZFSet_mem_toZFSet_iff.trans ord_lt_ord
theorem mark_inj : Function.Injective mark := by
  intro a b e
  exact Order.succ_injective (ord_injective (toZFSet_injective e))

def Agree (a : Cardinal.{0}) (s t : Z) := ∀ x ∈ mark a, x ∈ s ↔ x ∈ t
def Prefix (a : Cardinal.{0}) (s : Z) (b : Cardinal.{0}) (t : Z) :=
  (a = b ∨ (mark a ∈ mark b ∧ mark a ∈ t)) ∧ Agree a s t

def history (i : ℵ₀ ≤ a) (x : Index (Order.succ a)) : Z :=
  let h := i.trans (Order.le_succ _)
  listing h (parse h x).1
def place (i : ℵ₀ ≤ a) (x : Index (Order.succ a)) : Index (Order.succ a) :=
  (parse (i.trans (Order.le_succ _)) x).2.1

theorem onto (inf : ℵ₀ ≤ a) (l : s ∈ site (Order.succ a)) (y : Index (Order.succ a)) :
    ∃ x, history inf x = s ∧ place inf x = y := by
  let h := inf.trans (Order.le_succ _)
  obtain ⟨i,e⟩ := (Singular.Ranks.list_iff h _).mpr l
  refine ⟨(quad h).rank (i,y,i,y),?_⟩
  simp only [history,place,parse_rank,and_true]
  exact e

namespace Scale
variable (S : Scale κ)
def past (n : ℕ) := ZFSet.range (fun j : Fin n => mark (S.prev j.val))
theorem memPast {n : ℕ} {x : Z} : x ∈ S.past n ↔ ∃ j < n, mark (S.prev j) = x := by
  rw [past,ZFSet.mem_range]
  exact ⟨fun ⟨j,e⟩ => ⟨j,j.isLt,e⟩,fun ⟨j,l,e⟩ => ⟨⟨j,l⟩,e⟩⟩
theorem pastMark {m n : ℕ} : mark (S.prev m) ∈ S.past n ↔ m < n := by
  rw [memPast]
  refine ⟨fun ⟨j,l,e⟩ => ?_,fun l => ⟨m,l,rfl⟩⟩
  have k : j = m := S.increasing.injective (congrArg Order.succ (mark_inj e))
  exact k ▸ l

theorem pastSmall (n : ℕ) : Height.At (S.width n) (S.past n) := by
  have inf := S.inf n
  apply (Height.at_succ inf _).mpr
  have c := ZFSet.lift_card_range_le (f := fun j : Fin n => mark (S.prev j.val))
  simp only [Cardinal.lift_id] at c
  refine ZFSet.hereditarily_iff.mpr ⟨c.trans (mk_lt_aleph0.le.trans inf),?_⟩
  intro x e
  obtain ⟨j,l,rfl⟩ := (S.memPast).mp e
  apply (Height.at_succ inf _).mp
  apply smallOrd inf (ZFSet.isOrdinal_toZFSet _)
  rw [card_toZFSet,card_ord]
  exact Order.lt_succ_iff.mp (S.increasing l)

def Active (a : Cardinal.{0}) (s : Z) :=
  ∃ n, a = S.prev n ∧ Agree a s (S.past n)

theorem prevInj : Function.Injective S.prev :=
  fun _ _ e => S.increasing.injective (congrArg Order.succ e)
theorem active_iff (n : ℕ) :
    S.Active (S.prev n) s ↔ Agree (S.prev n) s (S.past n) := by
  refine ⟨fun ⟨j,e,d⟩ => ?_,fun d => ⟨n,rfl,d⟩⟩
  exact (S.prevInj e).symm ▸ d

theorem earlierAgree {m n : ℕ} (le : m ≤ n) : Agree (S.prev m) (S.past m) (S.past n) := by
  intro x l
  rw [memPast,memPast]
  refine ⟨fun ⟨j,h,e⟩ => ⟨j,h.trans_le le,e⟩,?_⟩
  rintro ⟨j,_,rfl⟩
  exact ⟨j,S.increasing.lt_iff_lt.mp (mark_lt.mp l),rfl⟩

theorem line {m n : ℕ} (le : m ≤ n) (x : S.Active (S.prev m) s)
    (y : S.Active (S.prev n) t) :
    Prefix (S.prev m) s (S.prev n) t := by
  have u := (S.active_iff m).mp x
  have v := (S.active_iff n).mp y
  rcases le.eq_or_lt with rfl|l
  · exact ⟨Or.inl rfl,fun z e => (u z e).trans (v z e).symm⟩
  have h := mark_lt.mpr (S.increasing l)
  exact ⟨Or.inr ⟨h,(v _ h).mpr (S.pastMark.mpr l)⟩,fun z e =>
    (u _ e).trans ((S.earlierAgree le z e).trans
      (v z ((ZFSet.isOrdinal_toZFSet _).mem_trans e h)).symm)⟩

theorem down (v : Prefix a s b t) (h : S.Active b t) : S.Active a s := by
  obtain ⟨n,rfl,d⟩ := h
  obtain ⟨rfl|⟨l,e⟩,u⟩ := v
  · exact ⟨n,rfl,fun z m => (u z m).trans (d z m)⟩
  obtain ⟨j,k,r⟩ := S.memPast.mp ((d _ l).mp e)
  obtain rfl := (mark_inj r).symm
  exact ⟨j,rfl,fun z m => (u z m).trans
    ((d z ((ZFSet.isOrdinal_toZFSet _).mem_trans m l)).trans
      (S.earlierAgree k.le z m).symm)⟩

theorem activeLabels (L : Singular.LocalGround κ) (n : ℕ) (y : Index (S.width n)) :
    ∃ x : Index (S.width n), S.Active (S.prev n) (history (S.inf n) x) ∧
      place (S.inf n) x = y := by
  have m := (site_eq (S.wide n)).mpr ⟨L.below (S.wideLt n).le _ (S.pastSmall n),S.pastSmall n⟩
  obtain ⟨x,e,p⟩ := onto (S.inf n) m y
  exact ⟨x,⟨n,rfl,fun _ _ => by rw [e]⟩,p⟩

end Scale
end SingularProduct.Moving
end
