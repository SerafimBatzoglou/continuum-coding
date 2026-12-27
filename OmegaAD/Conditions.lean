import OmegaAD.Promises

noncomputable section
namespace OmegaAD.Spec
open Set OmegaAD.Tree
variable {T : Ground} {a b c : I} {x y : ℕ}

structure Cond (T : Ground) where
  ht : I
  pay : I → ℕ → ℚ
  off : ∀ a, ht < a → ∀ x, pay a x = 0
  strict : ∀ {a x b y}, b ≤ ht → T.below a x b y → pay a x < pay b y
  book : Set (Promise T)
  count : book.Countable
  early : ∀ Γ ∈ book, Γ.start ≤ ht
  honors : ∀ Γ ∈ book, ∀ H ∈ Γ.family ht, Fulfills H (pay ht)

namespace Cond
variable {p q r : Cond T}

structure Ext (q p : Cond T) : Prop where
  ht : p.ht ≤ q.ht
  same : ∀ a ≤ p.ht, q.pay a = p.pay a
  sub : p.book ⊆ q.book

instance : PartialOrder (Cond T) where
  le := Ext
  le_refl _ := ⟨le_rfl,fun _ _ => rfl,subset_rfl⟩
  le_trans _ _ _ u v := ⟨v.ht.trans u.ht,
    fun a h => (u.same a (h.trans v.ht)).trans (v.same a h),v.sub.trans u.sub⟩
  le_antisymm p q u v := by
    have a := le_antisymm v.ht u.ht
    have b : p.pay = q.pay := by
      funext j
      rcases le_or_gt j q.ht with l|l
      · exact u.same j l
      · exact funext fun i => (p.off j (a.trans_lt l) i).trans (q.off j l i).symm
    have c := Subset.antisymm v.sub u.sub
    cases p
    cases q
    congr

def start (T : Ground) : Cond T where
  ht := nat 0
  pay _ _ := 0
  off _ _ _ := rfl
  strict h k := ((Pattern.zero_le _).not_gt ((T.typed k).1.trans_le h)).elim
  book := ∅
  count := countable_empty
  early _ m := m.elim
  honors _ m := m.elim

instance : Nonempty (Cond T) := ⟨start T⟩

def value (p : Cond T) (b : I) (x : ℕ) := p.pay p.ht (T.anc p.ht b x)

@[simp] theorem at_top (p : Cond T) (x : ℕ) : p.value p.ht x = p.pay p.ht x := by
  simp [value]

theorem at_anc (p : Cond T) (u : p.ht ≤ b) (l : b ≤ c) (k : Label c x) :
    p.value b (T.anc b c x) = p.value c x := by
  simp only [value,T.anc_comp u l k]

theorem value_mono (e : q ≤ p) (u : q.ht ≤ b) (k : Label b x) :
    p.value b x ≤ q.value b x := by
  unfold value
  rw [← e.same _ le_rfl]
  rcases e.ht.eq_or_lt with d|d
  · rw [d]
  exact (q.strict le_rfl (T.anc_lt d u k)).le

def add (p : Cond T) (Γ : Promise T) (l : Γ.start ≤ p.ht)
    (h : ∀ H ∈ Γ.family p.ht, Fulfills H (p.pay p.ht)) : Cond T where
  ht := p.ht
  pay := p.pay
  off := p.off
  strict := p.strict
  book := insert Γ p.book
  count := p.count.insert _
  early := by
    rintro _ (rfl|m)
    · exact l
    · exact p.early _ m
  honors := by
    rintro _ (rfl|m)
    · exact h
    · exact p.honors _ m

theorem add_le (p : Cond T) (Γ : Promise T) (l h) : p.add Γ l h ≤ p :=
  ⟨le_rfl,fun _ _ => rfl,subset_insert ..⟩

def bounds (p : Cond T) (b : I) (s : Set (ℕ × ℚ)) :=
  p.ht ≤ b ∧ ∀ t ∈ s, Label b t.1 ∧ p.value b t.1 < t.2

def above (p : Cond T) (b : I) (w : Word ℕ) :=
  p.ht ≤ b ∧ w.Legal b ∧ w.Above (p.value b)

theorem lift (p : Cond T) (l : p.ht ≤ b)
    {Γ : Promise T} (m : Γ ∈ p.book) {H : Req ℕ} (t : H ∈ Γ.family b)
    (s : Set ℕ) (u : s.Finite) : ∃ w ∈ H, w.Avoids s ∧ p.above b w := by
  obtain ⟨w,z,d,h⟩ := lift_req (p.honors Γ m _ (Γ.down t (p.early _ m) l)) s u
  exact ⟨w,z,d,l,(Γ.shape _ _ t w z).2.1,h⟩

end Cond
end OmegaAD.Spec
