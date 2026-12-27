import OmegaAD.Family
import Continuum.Packing

/-! Canonical ordinal coordinates. The binary maximum-lex pairing can be
iterated, so only one ternary graph is needed in the universal block. -/
noncomputable section
namespace OmegaAD
open Cardinal Set Continuum Packing

abbrev nat := Packing.nat aleph0_lt_aleph_one.le
abbrev bit := Packing.bit aleph0_lt_aleph_one.le
def square := (coord aleph0_lt_aleph_one.le).pair (coord aleph0_lt_aleph_one.le)
def ix (a b : I) : I := square.rank (a,b)

def earlier (a b c d : I) : Prop :=
  max a b < max c d ∨ (max a b = max c d ∧ (a < c ∨ a = c ∧ b < d))

theorem ix_lt (a b c d : I) : ix a b < ix c d ↔ earlier a b c d := by
  rw [ix,ix,← Index.rank_lt_rank,Block.rank_eq,Block.rank_eq,
    Ordinal.typein_lt_typein,Block.earlier_iff]
  exact or_congr Iff.rfl (and_congr Iff.rfl Prod.lex_def)

theorem ix_inj {a b c d : I} (e : ix a b = ix c d) : a = c ∧ b = d :=
  Prod.mk.inj (square.rank.injective e)

theorem ix_onto (u : I) : ∃ a b, ix a b = u := by
  have di : StrictMono fun a : I => ix a a := by
    intro a b h
    exact (ix_lt ..).mpr (Or.inl (by simpa using h))
  have lt : Index.rank u < Ordinal.type square.earlier := by
    have hi := Index.rank_lt_rank.mpr (show u < ix (Classical.choose
      (regular_mu.no_max.exists_gt u)) (Classical.choose (regular_mu.no_max.exists_gt u))
      from (Classical.choose_spec (regular_mu.no_max.exists_gt u)).trans_le (di.id_le _))
    rw [ix,Block.rank_eq] at hi
    exact hi.trans (Ordinal.typein_lt_type _ _)
  obtain ⟨⟨a,b⟩,h⟩ := Ordinal.typein_surj square.earlier lt
  refine ⟨a,b,Index.rank_inj ?_⟩
  rw [ix,Block.rank_eq,h]

def inc : I ↪ I where
  toFun x := Index.ofOrd _ ((isSuccLimit_ord aleph0_lt_aleph_one.le).succ_lt (Index.rank_lt x))
  inj' := by
    intro a b h
    apply Index.rank_inj
    apply Order.succ_injective
    simpa only [Index.rank_ofOrd] using congrArg Index.rank h

theorem inc_rank (a : I) : Index.rank (inc a) = Order.succ (Index.rank a) :=
  Index.rank_ofOrd ((isSuccLimit_ord aleph0_lt_aleph_one.le).succ_lt (Index.rank_lt a))

theorem inc_higher (a : I) : a < inc a := by
  rw [← Index.rank_lt_rank,inc_rank]
  exact Order.lt_succ _

theorem inc_le {a b : I} : inc a ≤ b ↔ a < b := by
  rw [← not_lt,← Index.rank_lt_rank,← Index.rank_lt_rank (i := a) (j := b)]
  rw [inc_rank,Order.lt_succ_iff,not_le]

def limits : Bits := {d | nat 0 < d ∧ ∀ a < d, inc a < d}

theorem limits_club : IsClub limits := by
  let _ := regular_mu.no_max
  exact (regular_mu.closed_points inc).Ioi_inter (nat 0)

def coords : Layout where
  mark := ⟨fun p => inc (ix p.1 (ix p.2.1 (bit p.2.2))),by
    rintro ⟨a,i,t⟩ ⟨b,j,u⟩ e
    obtain ⟨ab,ij⟩ := ix_inj (inc.injective e)
    obtain ⟨ij,tu⟩ := ix_inj ij
    exact Prod.ext ab (Prod.ext ij (bit.injective tu))⟩
  zone := limits
  apart a i t h := lt_irrefl _ (h.2 _ (inc_higher _))

def Tracks (C b : Bits) : Bits :=
  {x | (∃ i ∈ C, x = ix i (nat 0)) ∨ ∃ i ∈ b, x = ix i (nat 1)}

theorem track_left (C b : Bits) (i : I) : ix i (nat 0) ∈ Tracks C b ↔ i ∈ C := by
  constructor
  · rintro (⟨j,hj,h⟩ | ⟨j,_,h⟩)
    · exact (ix_inj h).1.symm ▸ hj
    · exact (Nat.zero_ne_one (nat.injective (ix_inj h).2)).elim
  · exact fun h => Or.inl ⟨_,h,rfl⟩

theorem track_right (C b : Bits) (i : I) : ix i (nat 1) ∈ Tracks C b ↔ i ∈ b := by
  constructor
  · rintro (⟨j,_,h⟩ | ⟨j,hj,h⟩)
    · exact (Nat.one_ne_zero (nat.injective (ix_inj h).2)).elim
    · exact (ix_inj h).1.symm ▸ hj
  · exact fun h => Or.inr ⟨_,h,rfl⟩

theorem tracks_inj (C : Bits) : Function.Injective (Tracks C) := by
  intro b c h
  ext i
  rw [← track_right C b,← track_right C c,h]

def Diamond (D : I → Bits) : Prop :=
  ∀ z : Bits, Stationary {d | Agrees d (D d) z}

theorem guessed {e : Table} (h : Diamond e.guess) (z : Bits) :
    Stationary (coords.Extra e z) := by
  intro c hc
  obtain ⟨i,⟨a,b⟩,d⟩ := h z _ (hc.inter regular_mu.cof_ne limits_club)
  exact ⟨i,a,b,d⟩
end OmegaAD
