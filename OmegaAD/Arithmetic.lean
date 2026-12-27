import OmegaAD.Assembly

/-! Three universal auxiliary sets for finite offsets, parity and addition by
a natural. The block rules determine them on every coordinate we access. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Value Forcing Pattern
variable {P : Type} [Preorder P] {p q : P}
def NatI (a : I) := ∃ n, a = nat n

theorem nat_inc (a : I) : NatI (inc a) ↔ NatI a := by
  constructor
  · rintro ⟨n,e⟩
    cases n with
    | zero => exact (zero_start ⟨a,e⟩).elim
    | succ n =>
      rw [nat_succ] at e
      exact ⟨n,inc.injective e⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n+1,(nat_succ n).symm⟩

theorem nat_start {a : I} (h : Start a) : NatI a ↔ a = nat 0 := by
  constructor
  · rintro ⟨n,rfl⟩
    cases n with
    | zero => rfl
    | succ n => exact (h ⟨nat n,(nat_succ n).symm⟩).elim
  · exact fun e => ⟨0,e⟩

namespace Pack
variable (b : Pack P)
def J (a n c : I) := b.jump (ix a (ix n c))

def base : Value P := ⨅ a : I, (const P (Start a))ᶜ ⊔
  ((b.odds a)ᶜ ⊓ bi (b.finite a) (const P (a = nat 0)))

def step : Value P := ⨅ a : I,
  bi (b.odds (inc a)) (b.odds a)ᶜ ⊓ bi (b.finite (inc a)) (b.finite a)

def origin : Value P := ⨅ a, ⨅ c, bi (b.J a (nat 0) c) (const P (c = a))

def recurse : Value P := ⨅ a, ⨅ n, ⨅ c, (b.finite n)ᶜ ⊔
  bi (b.J a (inc n) c) (⨆ d, b.J a n d ⊓ const P (inc d = c))

def laws : Value P := b.base ⊓ (b.step ⊓ (b.origin ⊓ b.recurse))

variable {b}
theorem natural (h : b.laws.atCond p) (a : I) :
    (b.finite a).atCond p ↔ NatI a := by
  induction a using (wellFounded_lt (α := I)).induction with
  | h a ih =>
    by_cases s : ∃ c, inc c = a
    · obtain ⟨c,rfl⟩ := s
      have u := (all_at ..).mp h.2.1 c
      exact (bi_at.mp u.2 p le_rfl).trans ((ih c (inc_higher c)).trans (nat_inc c).symm)
    · have u := (imp_at ..).mp ((all_at ..).mp h.1 a) p le_rfl s
      exact (bi_at.mp u.2 p le_rfl).trans (nat_start s).symm

theorem parity (h : b.laws.atCond p) (a : I) :
    (b.odds a).atCond p ↔ odd a = true := by
  induction a using (wellFounded_lt (α := I)).induction generalizing p with
  | h a ih =>
    by_cases s : ∃ c, inc c = a
    · obtain ⟨c,rfl⟩ := s
      have u := (all_at ..).mp h.2.1 c
      rw [bi_at.mp u.1 p le_rfl,odd_inc]
      constructor
      · intro e
        have f : odd c ≠ true := fun g => e p le_rfl ((ih c (inc_higher _) h).mpr g)
        simpa using f
      · intro e q k t
        have f := (ih c (inc_higher _) (b.laws.down k h)).mp t
        simp [f] at e
    · have u := (imp_at ..).mp ((all_at ..).mp h.1 a) p le_rfl s
      exact iff_of_false (u.1 p le_rfl) (fun e =>
        Bool.false_ne_true ((Start.even s).symm.trans e))

theorem jump_at (h : b.laws.atCond p) (a : I) (n : ℕ) (c : I) :
    (b.J a (nat n) c).atCond p ↔ c = OmegaAD.jump a n := by
  induction n generalizing p c with
  | zero =>
    exact bi_at.mp ((all_at ..).mp ((all_at ..).mp h.2.2.1 a) c) p le_rfl
  | succ n ih =>
    have r := h.2.2.2
    simp only [recurse,all_at,imp_at,bi_at] at r
    have t := r a (nat n) c p le_rfl ((natural h _).mpr ⟨n,rfl⟩) p le_rfl
    rw [nat_succ,t,some_at,jump_succ]
    constructor
    · intro e
      obtain ⟨q,k,d,u,f⟩ := e p le_rfl
      change inc d = c at f
      exact f.symm.trans (congrArg inc ((ih (b.laws.down k h) d).mp u))
    · rintro rfl q k
      exact ⟨q,le_rfl,_,(ih (b.laws.down k h) _).mpr rfl,rfl⟩

def canonical (Y : Forcing.Name P) : Pack P :=
  ⟨Y,fun a => const P (odd a = true),fun i => const P (∃ a n, i = ix a (ix (nat n) (OmegaAD.jump a n))),
    fun a => const P (NatI a)⟩

theorem canonical_J (Y : Forcing.Name P) (a c : I) (n : ℕ) (p : P) :
    ((canonical Y).J a (nat n) c).atCond p ↔ c = OmegaAD.jump a n := by
  constructor
  · rintro ⟨b,m,e⟩
    obtain ⟨rfl,h⟩ := ix_inj e
    obtain ⟨g,f⟩ := ix_inj h
    obtain rfl := nat.injective g
    exact f
  · rintro rfl
    exact ⟨_,_,rfl⟩

end Pack
end OmegaAD.Logic
