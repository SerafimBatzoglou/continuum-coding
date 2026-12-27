import OmegaAD.Drive

/-! The union lemma uses an arbitrary directed family. A larger
countable promise set is permitted for the isomorphic-model argument. -/
noncomputable section
namespace OmegaAD.Spec
open Set OmegaAD.Tree
variable {T : Ground} {δ : I}

def completeAt (T : Ground) (δ : I) (B : Set (Promise T)) (g : ℕ → ℚ) :=
  ∀ Γ ∈ B, ∀ H ∈ Γ.family δ, Fulfills H g

structure Coherent (s : Set (Cond T)) (δ : I) (g : ℕ → ℚ) : Prop where
  dir : ∀ p ∈ s, ∀ q ∈ s, ∃ r ∈ s, r ≤ p ∧ r ≤ q
  low : ∀ p ∈ s, p.ht < δ
  high : ∀ a < δ, ∃ p ∈ s, a ≤ p.ht
  above : ∀ p ∈ s, ∀ x, p.value δ x < g x

namespace Coherent
variable {s : Set (Cond T)} {g : ℕ → ℚ} (h : Coherent s δ g)

open Classical in
def pay (h : Coherent s δ g) (a : I) : ℕ → ℚ :=
  if l : a < δ then (h.high a l).choose.pay a else if a = δ then g else fun _ => 0

theorem old {p : Cond T} (m : p ∈ s) (a : I) (l : a ≤ p.ht) :
    h.pay a = p.pay a := by
  have u := l.trans_lt (h.low _ m)
  rw [pay,dite_eq_left u]
  obtain ⟨r,_,i,j⟩ := h.dir _ (h.high a u).choose_spec.1 p m
  exact (i.same _ (h.high a u).choose_spec.2).symm.trans (j.same _ l)

@[simp] theorem top : h.pay δ = g := by simp [pay]

theorem strict {a b : I} {x y : ℕ} (l : b ≤ δ) (d : T.below a x b y) :
    h.pay a x < h.pay b y := by
  have k := (T.typed d).1
  rcases l.eq_or_lt with rfl|l
  · obtain ⟨p,m,u⟩ := h.high a k
    rw [h.old m a u,h.top]
    exact (p.earlier d u (h.low p m)).trans_lt (h.above p m y)
  obtain ⟨p,m,u⟩ := h.high b l
  rw [h.old m a (k.le.trans u),h.old m b u]
  exact p.strict u d

def join (h : Coherent s δ g) (B : Set (Promise T)) (sm : B.Countable)
    (early : ∀ Γ ∈ B, Γ.start ≤ δ) (ok : completeAt T δ B g) : Cond T where
  ht := δ
  pay := h.pay
  off a l _ := by simp [pay,l.asymm,l.ne']
  strict := h.strict
  book := B
  count := sm
  early := early
  honors Γ m H t := by rw [h.top]; exact ok Γ m H t

theorem join_le {p : Cond T} (m : p ∈ s) {B : Set (Promise T)}
    {sm : B.Countable} {early : ∀ Γ ∈ B, Γ.start ≤ δ} {ok : completeAt T δ B g}
    (b : p.book ⊆ B) : h.join B sm early ok ≤ p :=
  ⟨(h.low _ m).le,h.old m,b⟩

end Coherent

theorem chain_good {r : ℕ → Cond T} {g : ℕ → ℚ} (d : Antitone r)
    (low : ∀ n, (r n).ht < δ) (high : ∀ a < δ, ∃ n, a ≤ (r n).ht)
    (above : ∀ n x, (r n).value δ x < g x) : Coherent (range r) δ g := by
  constructor
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨_,mem_range_self (max i j),d (le_max_left ..),d (le_max_right ..)⟩
  · rintro _ ⟨i,rfl⟩
    exact low i
  · intro a l
    obtain ⟨n,k⟩ := high a l
    exact ⟨_,mem_range_self n,k⟩
  · rintro _ ⟨i,rfl⟩
    exact above i

end OmegaAD.Spec
