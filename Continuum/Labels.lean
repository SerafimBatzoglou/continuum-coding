module

public import Continuum.Decisions

/-! # The ordinal labels on unordered triples -/

@[expose] public section
namespace Continuum
open Set

variable {V X : Type}

structure SymmetricTriple (T : Triples V) : Prop where
  front : ∀ {a b c}, T a b c → T b a c
  back : ∀ {a b c}, T a b c → T a c b

theorem SymmetricTriple.reorder {T : Triples V} (sym : SymmetricTriple T)
    {x y z a b c : V} (h : T x y z) (hd : Distinct a b c)
    (ha : a ∈ ({x,y,z} : Set V)) (hb : b ∈ ({x,y,z} : Set V)) (hc : c ∈ ({x,y,z} : Set V)) :
    T a b c := by
  have h₁ := sym.front h
  have h₂ := sym.back h
  have h₃ := sym.back h₁
  have h₄ := sym.front h₂
  have h₅ := sym.front h₃
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc
  unfold Distinct at hd
  grind

theorem symmetricJ {D : Graph V} (sym : ∀ {x y}, D x y → D y x) :
    SymmetricTriple (Hub.J D) := by
  constructor
  · rintro a b w ⟨⟨ab, aw, bw⟩, edge⟩
    refine ⟨⟨ab.symm, bw, aw⟩, ?_⟩
    rcases edge with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · right; right; right
      cases a <;> cases b <;> cases w <;> simp [Hub.link] at h ⊢ <;> first | exact h | exact sym h
  · rintro a b w ⟨⟨ab, aw, bw⟩, edge⟩
    refine ⟨⟨aw, ab, bw.symm⟩, ?_⟩
    rcases edge with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · right; right; right
      cases a <;> cases b <;> cases w <;> simp [Hub.link] at h ⊢ <;> first | exact h | exact sym h

theorem symmetricK (u : Seq) : SymmetricTriple (Presentation.K u) :=
  symmetricJ (Presentation.forest u).symm

theorem symmetricG (i : Mu) : SymmetricTriple (Tags.G i) := by
  constructor
  · rintro _ _ _ ⟨j, ne, a, b, w, rfl, rfl, rfl, h⟩
    exact ⟨j, ne, b, a, w, rfl, rfl, rfl, (symmetricK _).front h⟩
  · rintro _ _ _ ⟨j, ne, a, b, w, rfl, rfl, rfl, h⟩
    exact ⟨j, ne, a, w, b, rfl, rfl, rfl, (symmetricK _).back h⟩

theorem symmetricFree {G : Triples X} (sym : SymmetricTriple G) (z : V → Mu → X) :
    SymmetricTriple (Free G z) := by
  constructor
  · rintro _ _ _ ⟨ν, early, edge⟩
    refine ⟨ν, ?_, sym.front edge⟩
    intro δ h
    obtain ⟨a, b⟩ := early δ h
    exact ⟨a.symm, a.symm.trans b⟩
  · rintro _ _ _ ⟨ν, early, edge⟩
    exact ⟨ν, fun δ h => (early δ h).symm, sym.back edge⟩

theorem properFree {G : Triples X} (p : ProperTriples G) (z : V → Mu → X) :
    ProperTriples (Free G z) := by
  rintro a b w ⟨ν, _, edge⟩
  obtain ⟨h, k, l⟩ := p _ _ _ edge
  exact ⟨fun e => h (e ▸ rfl), fun e => k (e ▸ rfl), fun e => l (e ▸ rfl)⟩

end Continuum

namespace Continuum.Labels
open Cardinal Set Test
variable {V : Type} (tag : V → Mu) (z : V → Mu → Mu)

noncomputable def zero : Mu :=
  wellFounded_lt.min Set.univ ⟨Classical.choice mu_nonempty, mem_univ _⟩

theorem zero_le (ν : Mu) : zero ≤ ν :=
  le_of_not_gt (wellFounded_lt.not_lt_min Set.univ (mem_univ ν))

theorem zero_ord : indexOrd zero = 0 := by
  apply Ordinal.card_eq_zero.mp
  unfold indexOrd
  rw [Ordinal.card_typein, mk_eq_zero_iff]
  exact ⟨fun x => x.property.not_ge (zero_le _)⟩

noncomputable def real (ν : Mu) : RealCode := (code_exists ν).choose

theorem real_codes (ν : Mu) : Codes (real ν) ν := (code_exists ν).choose_spec

def splits (s : Set V) (ν : Mu) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, z x ν ≠ z y ν

def charged (s : Set V) : Prop :=
  ∃ i : Mu, (∀ x ∈ s, tag x = i) ∧ ¬ ∃ x ∈ s, ∃ y ∈ s, ∃ w ∈ s, Free (Tags.G i) z x y w

/-- The label is defined on sets and only queried on three-element sets. -/
noncomputable def label (s : Set V) : RealCode := by
  classical
  exact if h : charged tag z s ∧ {ν | splits z s ν}.Nonempty then
    real (wellFounded_lt.min _ h.2) else real zero

theorem free_label {i : Mu} {x y w : V} (tx : tag x = i)
    (h : Free (Tags.G i) z x y w) : label tag z {x,y,w} = real zero := by
  have no : ¬ charged tag z {x,y,w} := by
    rintro ⟨k, same, bad⟩
    have ek : i = k := tx.symm.trans (same x (by simp))
    subst k
    exact bad ⟨x, by simp, y, by simp, w, by simp, h⟩
  simp [label, no]

theorem mixed_label {s : Set V} {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (ne : tag x ≠ tag y) : label tag z s = real zero := by
  have no : ¬ charged tag z s := by
    rintro ⟨i, h, _⟩
    exact ne ((h x hx).trans (h y hy).symm)
  simp [label, no]

theorem nonfree_label (inj : Function.Injective z) {i : Mu} {x y w : V}
    (tx : tag x = i) (ty : tag y = i) (tw : tag w = i) (dist : Distinct x y w)
    (no : ¬ Free (Tags.G i) z x y w) :
    ∃ ν, Together z ν x y w ∧ ¬ (z x ν = z y ν ∧ z x ν = z w ν) ∧
      label tag z {x,y,w} = real ν := by
  let s : Set V := {x,y,w}
  have h : charged tag z s := by
    refine ⟨i, ?_, ?_⟩
    · intro a ha
      simp only [s, mem_insert_iff, mem_singleton_iff] at ha
      grind
    · rintro ⟨a, ha, b, hb, c, hc, edge⟩
      have d := properFree (Tags.properG i) z _ _ _ edge
      have full : s = {a,b,c} := by
        have sub : ({a,b,c} : Set V) ⊆ s := by simp [insert_subset_iff,ha,hb,hc]
        have size : ncard s = 3 := ncard_eq_three.mpr
          ⟨x,y,w,dist.1,dist.2.1,dist.2.2,rfl⟩
        have size' : ncard ({a,b,c} : Set V) = 3 := ncard_eq_three.mpr
          ⟨a,b,c,d.1,d.2.1,d.2.2,rfl⟩
        exact (eq_of_subset_of_ncard_le sub (by rw [size, size'])
          (finite_of_ncard_ne_zero (by omega))).symm
      apply no
      apply (symmetricFree (symmetricG i) z).reorder edge dist <;> rw [← full] <;> simp [s]
  let H := {ν | splits z s ν}
  have ex : H.Nonempty := by
    by_contra bad
    apply dist.1
    apply inj
    funext δ
    exact of_not_not (fun e => bad ⟨δ, x, by simp [s], y, by simp [s], e⟩)
  let ν := wellFounded_lt.min H ex
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro δ hδ
    have eq (a : V) (ha : a ∈ s) : z x δ = z a δ :=
      of_not_not (fun ne => wellFounded_lt.not_lt_min H
        (show δ ∈ H from ⟨x, by simp [s], a, ha, ne⟩) hδ)
    exact ⟨eq y (by simp [s]), eq w (by simp [s])⟩
  · rintro ⟨e₁,e₂⟩
    obtain ⟨a, ha, b, hb, ne⟩ := wellFounded_lt.min_mem H ex
    change z a ν ≠ z b ν at ne
    simp only [s, mem_insert_iff, mem_singleton_iff] at ha hb
    grind
  · change label tag z s = _
    unfold label
    rw [dite_eq_left (show charged tag z s ∧ H.Nonempty from ⟨h, ex⟩)]

/-- Only indexed ground prefix lists are needed for the positive direction.
We use CH to build such lists separately, before the real-adding step. -/
theorem prefix_colors (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (δ : Mu) :
    ∃ color : V → Mu, PrefixColors z δ color := by
  let _ := mu_initial δ
  obtain ⟨e⟩ := (le_def _ _).mp
    ((mu_functions ch {ν : Mu // ν < δ}).trans_eq (mk_ord_toType ℵ₁).symm)
  exact ⟨fun x => e (fun ν => z x ν.val),
    fun x y h ν hν => congrFun (e.injective h) ⟨ν,hν⟩⟩

end Continuum.Labels
