import OmegaAD.Reals

/-! Tail presentations. An index-i tree starts contributing at i+1.
Only the levels strictly above i and their predecessor maps are used.
The initial trees at birth need not be coherent with one another. -/
noncomputable section
namespace OmegaAD.Tail
open Continuum Tree Pattern
variable {i a b c : I}

structure Seed (i : I) where
  pred : I → I → ℕ → ℕ
  self : ∀ {a}, i < a → ∀ x, pred a a x = x
  comp : ∀ {a b c}, i < a → a ≤ b → b ≤ c → ∀ z, pred a b (pred b c z) = pred a c z
  onto : ∀ {a b}, i < a → a ≤ b → ∀ x, ∃ y, pred a b y = x
  split : ∀ {a}, i < a → ∀ x n, ∃ y > n, pred a (inc a) y = x
  unique : ∀ {c}, i < c → c ∈ limits → ∀ x y, x ≠ y →
    ∃ a, i < a ∧ a < c ∧ pred a c x ≠ pred a c y

def route (U : Seed (nat 0)) (V : Seed i) (a b : I) (x : ℕ) : ℕ :=
  if i < a then V.pred a b x
  else if i < b then U.pred a (inc i) (V.pred (inc i) b x)
  else U.pred a b x

def splice (U : Seed (nat 0)) (V : Seed i) : Seed (nat 0) where
  pred := route U V
  self := by
    intro a ha x
    by_cases k : i < a
    · simp [route,k,V.self k]
    · simp [route,k,U.self ha]
  comp := by
    intro a b c ha ab bc z
    by_cases j : i < a
    · simp only [route,ite_eq_left j,ite_eq_left (j.trans_le ab)]
      exact V.comp j ab bc z
    by_cases k : i < b
    · simp only [route,ite_eq_right j,ite_eq_left k,ite_eq_left (k.trans_le bc)]
      rw [V.comp (inc_higher _) (inc_le.mpr k) bc]
    by_cases l : i < c
    · simp only [route,ite_eq_right j,ite_eq_right k,ite_eq_left l]
      rw [U.comp ha ab ((le_of_not_gt k).trans (inc_higher _).le)]
    · simpa only [route,ite_eq_right j,ite_eq_right k,ite_eq_right l] using U.comp ha ab bc z
  onto := by
    intro a b ha ab x
    by_cases j : i < a
    · simpa only [route,ite_eq_left j] using V.onto j ab x
    by_cases k : i < b
    · obtain ⟨z,h⟩ := U.onto ha ((le_of_not_gt j).trans (inc_higher _).le) x
      obtain ⟨y,l⟩ := V.onto (inc_higher _) (inc_le.mpr k) z
      exact ⟨y,by simp [route,j,k,l,h]⟩
    · simpa only [route,ite_eq_right j,ite_eq_right k] using U.onto ha ab x
  split := by
    intro a ha x n
    rcases lt_trichotomy a i with j|rfl|j
    · have h := not_lt.mpr (inc_le.mpr j)
      simpa only [route,ite_eq_right j.asymm,ite_eq_right h] using U.split ha x n
    · simpa [route,inc_higher,V.self (inc_higher _)] using U.split ha x n
    · simpa only [route,ite_eq_left j] using V.split j x n
  unique := by
    intro c hc lim x y ne
    by_cases k : i < c
    · obtain ⟨a,j,l,t⟩ := V.unique k lim x y ne
      exact ⟨a,(zero_le _).trans_lt j,l,by simpa [route,j] using t⟩
    · obtain ⟨a,j,l,t⟩ := U.unique hc lim x y ne
      exact ⟨a,j,l,by simpa [route,k,not_lt.mpr (l.le.trans (le_of_not_gt k))] using t⟩

def rooted (U : Seed (nat 0)) : Ground where
  below a x b y := a < b ∧ x = (if a = nat 0 then 0 else U.pred a b y)
  typed := by
    rintro a b x y ⟨l,rfl⟩
    exact ⟨l,fun e => ite_eq_left e,fun e => ((zero_le a).not_gt (l.trans_eq e)).elim⟩
  trans := by
    rintro a b c _ _ z ⟨l,rfl⟩ ⟨k,rfl⟩
    refine ⟨l.trans k,?_⟩
    by_cases h : a = nat 0
    · simp [h]
    · have j := (zero_le a).lt_of_ne (Ne.symm h)
      simp [h,(j.trans l).ne',U.comp j l.le k.le]
  linear := by
    rintro a b c _ _ z ⟨_,rfl⟩ ⟨k,rfl⟩ l
    refine ⟨l,?_⟩
    by_cases h : a = nat 0
    · simp [h]
    · have j := (zero_le a).lt_of_ne (Ne.symm h)
      simp [h,(j.trans l).ne',U.comp j l.le k.le]
  unique := fun h k => h.2.trans k.2.symm
  project := fun k _ => ⟨_,k,rfl⟩
  extend := by
    intro a b x l m
    rcases (zero_le a).eq_or_lt with e|j
    · exact ⟨0,l,by simp [m e.symm,e]⟩
    · obtain ⟨y,h⟩ := U.onto j l.le x
      exact ⟨y,l,by simp [j.ne',h]⟩
  split := by
    intro a x m n
    rcases (zero_le a).eq_or_lt with e|j
    · exact ⟨n+1,Nat.lt_succ_self _,inc_higher _,by simp [m e.symm,e]⟩
    · obtain ⟨y,k,h⟩ := U.split j x n
      exact ⟨y,k,inc_higher _,by simp [j.ne',h]⟩
  hausdorff := by
    intro c x y l n
    obtain ⟨a,j,k,h⟩ := U.unique l.1 l x y n
    exact ⟨a,U.pred a c x,⟨k,by simp [j.ne']⟩,fun m => h (by simpa [j.ne'] using m.2)⟩

abbrev Forest := ∀ i : I, Seed i

def trees (U : Forest) (i : I) := rooted (splice (U (nat 0)) (U i))

theorem tail {U : Forest} {x y : ℕ} (j : i < a) :
    (trees U i).below a x b y ↔ a < b ∧ (U i).pred a b y = x := by
  simp [trees,rooted,splice,route,j,((zero_le _).trans_lt j).ne',eq_comm]

end OmegaAD.Tail
