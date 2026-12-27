import OmegaAD.Sorted

/-! The exact reserved quadruples, including the noncanonical order codes. -/
noncomputable section
namespace OmegaAD.Pattern
open Continuum

structure Orders where
  f : I → ℕ → I
  valid : ∀ a n, f a n < length a
  onto : ∀ a i, i < length a → ∃ n, f a n = i

def reserve (U : Orders) (pair : Slot) (X : Bits) (a b c d : I) : Prop :=
  (∃ i n m, Start i ∧ a = jump i 1 ∧ b = jump i 3 ∧ c = jump i 4 ∧
    d = jump i (5 + pair n m) ∧ U.f i n < U.f i m) ∨
  (a = nat 3 ∧ b = nat 5 ∧ c = nat 6 ∧ d ∈ X)

def spec (U : Orders) (pair : Slot) (X : Bits) (a b c d : I) : Prop :=
  match odd a, odd b, odd c, odd d with
  | false,false,false,false | true,true,true,true
  | true,false,true,false | true,false,false,true => True
  | false,false,true,true => Start a
  | false,true,true,true | true,false,true,true => inc a = b
  | true,true,false,_ => reserve U pair X a b c d
  | _,_,_,_ => False

def ground (U : Orders) (pair : Slot) (X : Bits) : Column := build (spec U pair X)

variable (U : Orders) (pair : Slot) (X : Bits)
theorem rule_ground : Rule (ground U pair X) where
  small _ _ h := Or.inl h
  bound := build_bound _
  same := by
    intro a b c d h e f g
    rw [ground,build_Q _ h]
    unfold spec
    rw [← e,← f,← g]
    cases odd a <;> trivial
  eoeo := by
    intro a b c d h i j k l
    rw [ground,build_Q _ h]
    simp [spec,i,j,k,l]
  oeee := by
    intro a b c d h i j k l
    rw [ground,build_Q _ h]
    simp [spec,i,j,k,l]
  oeoe := by
    intro a b c d h i j k l
    rw [ground,build_Q _ h]
    simp [spec,i,j,k,l]
  oeeo := by
    intro a b c d h i j k l
    rw [ground,build_Q _ h]
    simp [spec,i,j,k,l]
  eeoo := by
    intro a b c d h i j k l
    rw [ground,build_Q _ h]
    simp [spec,i,j,k,l]
  next := by
    intro a b c d h ne k l
    rw [ground,build_Q _ h]
    cases i : odd a <;> cases j : odd b <;> simp_all only [ne_eq,not_true_eq_false]
      <;> simp [spec,i,j,k,l]

theorem nat_lt {m n : ℕ} : nat m < nat n ↔ m < n := by
  rw [← Index.rank_lt_rank,nat_rank,nat_rank,Nat.cast_lt]

theorem nat_succ (n : ℕ) : nat (n+1) = inc (nat n) := by
  apply Index.rank_inj
  rw [inc_rank,nat_rank,nat_rank,Nat.cast_succ]
  rfl

theorem jump_nat (n : ℕ) : jump (nat 0) n = nat n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jump_succ,ih,nat_succ]

theorem sep {a : I} (s : Start a) : jump a 1 ≠ nat 3 := by
  rw [← jump_nat 3]
  exact fun h => (by decide : (1 : ℕ) ≠ 3) (jump_inj s zero_start h).2

def PairInj (pair : Slot) := ∀ {n m u v}, pair n m = pair u v → n = u ∧ m = v

theorem ground_probe (inj : PairInj pair) {a : I} (s : Start a) (n m : ℕ) :
    probe (ground U pair X) a (pair n m) ↔ U.f a n < U.f a m := by
  have f : Four (jump a 1) (jump a 3) (jump a 4) (jump a (5+pair n m)) :=
    ⟨jump_mono a (by decide),jump_mono a (by decide),jump_mono a (by omega)⟩
  rw [probe,ground,build_Q _ f]
  unfold spec
  rw [odd_jump s 1,odd_jump s 3,odd_jump s 4]
  change reserve U pair X _ _ _ _ ↔ _
  constructor
  · rintro (⟨i,u,v,t,h,_,_,e,k⟩ | ⟨h,_⟩)
    · obtain rfl := (jump_inj s t h).1
      obtain ⟨rfl,rfl⟩ := inj (Nat.add_left_cancel ((jump_mono _).injective e))
      exact k
    · exact (sep s h).elim
  · exact fun h => Or.inl ⟨a,n,m,s,rfl,rfl,rfl,rfl,h⟩

theorem data_four {d : I} (l : nat 6 < d) : Four (nat 3) (nat 5) (nat 6) d :=
  ⟨nat_lt.mpr (by decide),nat_lt.mpr (by decide),l⟩

theorem data_ground {d : I} (l : nat 6 < d) :
    Q (ground U pair X) (nat 3) (nat 5) (nat 6) d ↔ d ∈ X := by
  have ho (n : ℕ) : odd (nat n) = alt n := (jump_nat n) ▸ odd_jump zero_start n
  rw [ground,build_Q _ (data_four l)]
  unfold spec
  rw [ho 3,ho 5,ho 6]
  change reserve U pair X _ _ _ _ ↔ _
  constructor
  · rintro (⟨_,_,_,s,h,_⟩ | ⟨_,_,_,e⟩)
    · exact (sep s h.symm).elim
    · exact e
  · exact fun h => Or.inr ⟨rfl,rfl,rfl,h⟩

theorem coded_ground (inj : PairInj pair) {P : Type} [Preorder P] (p : P) :
    Coded p (fun _ => ground U pair X) pair := by
  intro a s
  let A : Presentation p a :=
    { maps := fun _ n x => U.f a n = x
      down := fun _ h => h
      valid := by rintro q n i _ rfl; exact U.valid a n
      total := fun {q} _ n => ⟨q,le_rfl,_,rfl⟩
      onto := fun {q} _ i h => ⟨q,le_rfl,U.onto a i h⟩ }
  refine ⟨A,?_⟩
  intro q _ n m x y hx hy
  exact hx ▸ hy ▸ ground_probe U pair X inj s n m
end OmegaAD.Pattern
