import OmegaAD.OrderCode

/-! A cone-local version of comparison with the index sort fixed.
Only decisions about finite tuples and a small inverse bound are needed. -/
noncomputable section
namespace OmegaAD.Pattern
open Continuum StationaryName Cardinal

structure Rigid {P : Type} [Preorder P] {p : P} (F : Frame P p) (pair : Slot) : Prop where
  closure : ClosurePoints ℵ₁ P
  source : Coded p (fun _ => F.base) pair
  target : Coded p F.target pair
  localQ : ∀ {q}, q ≤ p → ∀ a b c d, Four a b c d →
    (∀ r ≤ q, ∃ u ≤ r, Q (F.target u) a b c d) → Q (F.target q) a b c d
  monoQ : ∀ {q r}, q ≤ p → r ≤ q → ∀ a b c d, Four a b c d →
    Q (F.target q) a b c d → Q (F.target r) a b c d

namespace Rigid
variable {P : Type} [Preorder P] {p q : P} {F : Frame P p} {pair : Slot}
    (H : Rigid F pair) {a b c d i : I}
include H

theorem fixed_start (l : q ≤ p) (ha : F.At q a i) (s : Start a) : a = i := by
  have t := (F.start H.closure l ha).mp s
  obtain ⟨A,e⟩ := H.target a s
  obtain ⟨B,f⟩ := H.source i t
  apply A.unique B s t l
  intro r k n m x y u v hx hy hu hv
  let z := pair n m
  have cp := H.closure
  obtain ⟨r₁,h₁,d₁⟩ := F.offset cp (k.trans l) (F.down k ha) 1
  have l₁ := h₁.trans k
  obtain ⟨r₂,h₂,d₂⟩ := F.offset cp (l₁.trans l) (F.down l₁ ha) 3
  have l₂ := h₂.trans l₁
  obtain ⟨r₃,h₃,d₃⟩ := F.offset cp (l₂.trans l) (F.down l₂ ha) 4
  have l₃ := h₃.trans l₂
  obtain ⟨r₄,h₄,d₄⟩ := F.offset cp (l₃.trans l) (F.down l₃ ha) (5+z)
  have L := h₄.trans (l₃.trans l)
  have g := h₄.trans h₃
  have j := g.trans h₂
  have w := j.trans h₁
  have T : Four (jump a 1) (jump a 3) (jump a 4) (jump a (5+z)) :=
    ⟨jump_mono a (by decide),jump_mono a (by decide),jump_mono a (by omega)⟩
  have eq := F.compare L T (F.down j d₁) (F.down g d₂) (F.down h₄ d₃) d₄
  exact (e r₄ L n m x y (A.down w hx) (A.down w hy)).symm.trans
    (eq.trans (f r₄ L n m u v (B.down w hu) (B.down w hv)))

theorem fixed (l : q ≤ p) (ha : F.At q a i) : a = i := by
  obtain ⟨b,n,s,rfl⟩ := has_start a
  induction n generalizing q i with
  | zero => exact H.fixed_start l ha s
  | succ n ih =>
    obtain ⟨r,k,j,hj⟩ := F.pick l (jump b n)
    have u := F.succ H.closure (k.trans l) hj (F.down k ha)
    exact (congrArg inc (ih (k.trans l) hj)).trans u

theorem support (l : q ≤ p) {s : S} (h : F.occ q a s) : s = {a} := by
  obtain ⟨i,rfl⟩ := F.singleton l h
  exact congrArg (fun t : I => ({t} : S)) (H.fixed l h).symm

theorem realize (l : q ≤ p) (a : I) : ∃ r ≤ q, F.At r a a := by
  obtain ⟨r,k,i,h⟩ := F.pick l a
  obtain rfl := H.fixed (k.trans l) h
  exact ⟨r,k,h⟩

theorem dense_eq (l : q ≤ p) (t : Four a b c d) :
    ∃ r ≤ q, Q (F.target r) a b c d ↔ Q F.base a b c d := by
  obtain ⟨s,k,ha⟩ := H.realize l a
  obtain ⟨u,m,hb⟩ := H.realize (k.trans l) b
  obtain ⟨v,n,hc⟩ := H.realize (m.trans (k.trans l)) c
  obtain ⟨r,g,hd⟩ := H.realize (n.trans (m.trans (k.trans l))) d
  have x := g.trans n
  have y := x.trans m
  have z := y.trans k
  exact ⟨r,z,F.compare (z.trans l) t (F.down y ha) (F.down x hb) (F.down g hc) hd⟩

theorem column (l : q ≤ p) (t : Four a b c d) :
    Q (F.target q) a b c d ↔ Q F.base a b c d := by
  constructor
  · intro h
    obtain ⟨r,k,g⟩ := H.dense_eq l t
    exact g.mp (H.monoQ l k a b c d t h)
  · intro h
    apply H.localQ l a b c d t
    intro r k
    obtain ⟨u,m,g⟩ := H.dense_eq (k.trans l) t
    exact ⟨u,m,g.mpr h⟩
end Rigid
end OmegaAD.Pattern
