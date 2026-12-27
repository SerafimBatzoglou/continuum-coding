import OmegaAD.Parity
import Continuum.ClosedPoints

/-! Local comparison data. The target column may depend on a strengthening.
Realizations need not be decided in the ground or functional. -/
noncomputable section
namespace OmegaAD.Pattern
open Continuum
abbrev S := Finset I
abbrev Column := S → Prop

def Four (a b c d : I) := a < b ∧ b < c ∧ c < d

def Q (T : Column) (a b c d : I) := T {a,b,c,d}

structure Rule (T : Column) : Prop where
  small : ∀ u : S, u.Nonempty → u.card ≤ 3 → T u
  bound : ∀ u, T u → u.card ≤ 4
  same : ∀ {a b c d}, Four a b c d → odd a = odd b → odd a = odd c →
    odd a = odd d → Q T a b c d
  eoeo : ∀ {a b c d}, Four a b c d → odd a = false → odd b = true →
    odd c = false → odd d = true → ¬ Q T a b c d
  oeee : ∀ {a b c d}, Four a b c d → odd a = true → odd b = false →
    odd c = false → odd d = false → ¬ Q T a b c d
  oeoe : ∀ {a b c d}, Four a b c d → odd a = true → odd b = false →
    odd c = true → odd d = false → Q T a b c d
  oeeo : ∀ {a b c d}, Four a b c d → odd a = true → odd b = false →
    odd c = false → odd d = true → Q T a b c d
  eeoo : ∀ {a b c d}, Four a b c d → odd a = false → odd b = false →
    odd c = true → odd d = true → (Q T a b c d ↔ Start a)
  next : ∀ {a b c d}, Four a b c d → odd a ≠ odd b →
    odd c = true → odd d = true → (Q T a b c d ↔ inc a = b)

structure Frame (P : Type) [Preorder P] (p : P) where
  base : Column
  target : P → Column
  root : Rule base
  rule : ∀ {q}, q ≤ p → Rule (target q)
  occ : P → I → S → Prop
  down : ∀ {q r i s}, r ≤ q → occ q i s → occ r i s
  total : ∀ {q}, q ≤ p → ∀ i, ∃ r ≤ q, ∃ s, occ r i s
  nonempty : ∀ {q i s}, q ≤ p → occ q i s → s.Nonempty
  one : ∀ {q i s}, q ≤ p → occ q i s → base s
  four : ∀ {q a b c d s t u v}, q ≤ p → Four a b c d →
    occ q a s → occ q b t → occ q c u → occ q d v →
    (Q (target q) a b c d ↔ base (s ∪ t ∪ u ∪ v))
  five : ∀ {q a b c d e s}, q ≤ p → Four a b c d → d < e →
    occ q a s → occ q b s → occ q c s → occ q d s → occ q e s → ¬base s

namespace Frame
variable {P : Type} [Preorder P] {p q r : P} (F : Frame P p)

def BoundedBy (s : S) (q : P) (a : I) : Prop :=
  ∀ r ≤ q, ∀ b > a, ¬F.occ r b s

theorem bounded (l : q ≤ p) (s : S) :
    ∃ r ≤ q, ∃ a, F.BoundedBy s r a := by
  by_contra! h
  unfold BoundedBy at h
  push Not at h
  obtain ⟨q₁,l₁,a,_,ha⟩ := h q le_rfl (nat 0)
  obtain ⟨q₂,l₂,b,ab,hb⟩ := h q₁ l₁ a
  obtain ⟨q₃,l₃,c,bc,hc⟩ := h q₂ (l₂.trans l₁) b
  obtain ⟨q₄,l₄,d,cd,hd⟩ := h q₃ (l₃.trans (l₂.trans l₁)) c
  obtain ⟨q₅,l₅,e,de,he⟩ := h q₄ (l₄.trans (l₃.trans (l₂.trans l₁))) d
  have m := l₅.trans l₄
  have n := m.trans l₃
  have k := n.trans l₂
  have j := k.trans (l₁.trans l)
  exact F.five j ⟨ab,bc,cd⟩ de (F.down k ha) (F.down n hb)
    (F.down m hc) (F.down l₅ hd) he (F.one j he)

theorem bound_many (l : q ≤ p) (D : Finset S) :
    ∃ r ≤ q, ∃ a, ∀ s ∈ D, F.BoundedBy s r a := by
  induction D using Finset.induction_on generalizing q with
  | empty => exact ⟨q,le_rfl,nat 0,by simp⟩
  | @insert s d _ ih =>
    obtain ⟨u,k,a,g⟩ := F.bounded l s
    obtain ⟨r,m,b,h⟩ := ih (k.trans l)
    refine ⟨r,m.trans k,max a b,?_⟩
    intro t ht v hv i hi
    rcases Finset.mem_insert.mp ht with rfl | e
    · exact g v (hv.trans m) i (lt_of_le_of_lt (le_max_left ..) hi)
    · exact h t e v hv i (lt_of_le_of_lt (le_max_right ..) hi)

theorem grow (l : q ≤ p) (a : I) (x : Bool) (D : S) :
    ∃ r ≤ q, ∃ b > a, odd b = x ∧ ∃ t, F.occ r b t ∧ D.card < (D ∪ t).card := by
  obtain ⟨v,k,i,h⟩ := F.bound_many l D.powerset
  obtain ⟨b,w,par⟩ := parity_late (max a i) x
  obtain ⟨r,m,t,ht⟩ := F.total (k.trans l) b
  refine ⟨r,m.trans k,b,(max_lt_iff.mp w).1,par,t,ht,Finset.card_lt_card ⟨Finset.subset_union_left,?_⟩⟩
  exact fun e => h t (Finset.mem_powerset.mpr (Finset.subset_union_right.trans e))
    r m b (max_lt_iff.mp w).2 ht

theorem singleton {a : I} {s : S} (l : q ≤ p) (h : F.occ q a s) :
    ∃ i, s = {i} := by
  obtain ⟨u,k,b,ab,ob,t,ht,c₁⟩ := F.grow l a (odd a) s
  obtain ⟨v,m,c,bc,oc,y,hy,c₂⟩ := F.grow (k.trans l) b (odd a) (s ∪ t)
  obtain ⟨r,n,d,cd,od,z,hz,c₃⟩ := F.grow (m.trans (k.trans l)) c (odd a) (s ∪ t ∪ y)
  have j := n.trans m
  have i := j.trans k
  have f : Four a b c d := ⟨ab,bc,cd⟩
  have ok := (F.rule (i.trans l)).same f ob.symm oc.symm od.symm
  have bd := F.root.bound _ ((F.four (i.trans l) f (F.down i h) (F.down j ht)
    (F.down n hy) hz).mp ok)
  have pos := Finset.card_pos.mpr (F.nonempty l h)
  exact Finset.card_eq_one.mp (by omega)

end Frame
end OmegaAD.Pattern
