module

public import Continuum.Transport
public import Continuum.OrdinalBound

/-! # Numbering countable supports with a common root -/

@[expose] public section
namespace Continuum
open Set Cardinal Function

/-- A single injection on the root and on every indexed petal. -/
structure Chart (I V : Type) where
  R : Type
  L : Type
  root_small : Countable R
  list_small : Countable L
  coord : R ⊕ (I × L) ↪ V

namespace Chart
attribute [instance] root_small list_small
variable {I J V : Type} (c : Chart I V)

abbrev Single := c.R ⊕ c.L
abbrev Triple := c.R ⊕ (Fin 3 × c.L)

def single (i : I) : c.Single ↪ V :=
  ((Embedding.refl _).sumMap ⟨fun l => (i,l), fun _ _ h => congrArg Prod.snd h⟩).trans c.coord

def sub (f : J ↪ I) : Chart J V where
  R := c.R
  L := c.L
  root_small := c.root_small
  list_small := c.list_small
  coord := ((Embedding.refl _).sumMap (f.prodMap (Embedding.refl _))).trans c.coord

def triple (a : Fin 3 ↪ I) : c.Triple ↪ V := (c.sub a).coord

def pos : c.Triple → c.Single := Sum.map id Prod.snd

def place (k : Fin 3) : c.Single ↪ c.Triple :=
  (Embedding.refl _).sumMap ⟨fun l => (k,l), fun _ _ h => congrArg Prod.snd h⟩

theorem single_sub (f : J ↪ I) (i : J) (x : c.Single) :
    (c.sub f).single i x = c.single (f i) x := by cases x <;> rfl

theorem triple_place (a : Fin 3 ↪ I) (k : Fin 3) (x : c.Single) :
    c.triple a (c.place k x) = c.single (a k) x := by cases x <;> rfl

/-- The position sets may be empty, finite, or countably infinite. -/
theorem thin (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (big : ℵ₁ < #I)
    (s : I → Set V) (small : ∀ i, (s i).Countable) :
    ∃ (J : Type) (f : J ↪ I) (c : Chart J V), ℵ₁ < #J ∧
      ∀ i, range (c.single i) = s (f i) := by
  obtain ⟨r,t,sys,large⟩ := Delta.powerset_system le_rfl (by rwa [succ_aleph0]) s
    (by rwa [succ_aleph0]) (fun i => mk_le_aleph0_iff.mpr (small i).to_subtype)
  rw [succ_aleph0] at large
  let d (i : I) := s i \ r
  have num (i) : ∃ e : d i → ℕ, Injective e := by
    let _ := ((small i).mono (show d i ⊆ s i from sdiff_subset)).to_subtype
    exact Countable.exists_injective_nat _
  choose e he using num
  obtain ⟨u,sub,sz,same⟩ := Delta.thin aleph0_lt_aleph_one.le t large
    (fun i => range (e i)) (by rw [mk_set, mk_nat, ch])
  obtain ⟨i₀,h₀⟩ : u.Nonempty := by
    by_contra! h
    simp [h] at sz
  let l := range (e i₀)
  let g (i : u) : l ≃ d i.val :=
    (Equiv.cast (congrArg (fun a : Set ℕ => ↥a) (same i₀ h₀ i.val i.property))).trans (Equiv.ofInjective _ (he i.val)).symm
  let p : u × l → V := fun x => (g x.1 x.2).val
  have pinj : Injective p := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    change (g i x).val = (g j y).val at eq
    have ij : i = j := by
      apply Subtype.ext
      by_contra ne
      have m : (g i x).val ∈ s j.val := eq.symm ▸ (g j y).property.1
      exact (g i x).property.2 (sys.2 _ (sub i.property) _ (sub j.property) ne
        ⟨(g i x).property.1,m⟩)
    subst j
    rw [(g i).injective (Subtype.ext eq)]
  let coord : r ⊕ (u × l) → V := Sum.elim Subtype.val p
  have inj : Injective coord := by
    rintro (x|⟨i,x⟩) (y|⟨j,y⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact ((g j y).property.2 ((show x.val = (g j y).val from h) ▸ x.property)).elim
    · exact ((g i x).property.2 ((show y.val = (g i x).val from h.symm) ▸ y.property)).elim
    · exact congrArg Sum.inr (pinj h)
  let c : Chart u V :=
    ⟨r, l, ((small i₀).mono (sys.1 _ (sub h₀))).to_subtype, inferInstance, ⟨coord, inj⟩⟩
  refine ⟨u, Embedding.subtype _, c, sz, ?_⟩
  intro i
  change range (c.single i) = s i.val
  ext v
  constructor
  · rintro ⟨x|x,rfl⟩
    · exact sys.1 _ (sub i.property) x.property
    · exact (g i x).property.1
  · intro hv
    by_cases hr : v ∈ r
    · exact ⟨Sum.inl ⟨v,hr⟩, rfl⟩
    · let w : d i.val := ⟨v,hv,hr⟩
      exact ⟨Sum.inr ((g i).symm w), congrArg Subtype.val ((g i).apply_symm_apply w)⟩

/-- Distinct coordinates in any one support have different prefixes below
one countable height. The empty support needs no exceptional case. -/
theorem separates {D : Type} [Countable D] (e : D ↪ V) {z : V → Mu → Mu}
    (inj : Injective z) :
    ∃ δ : Mu, ∀ x y : D, x ≠ y → ∃ ν < δ, z (e x) ν ≠ z (e y) ν := by
  let U := {p : D × D // p.1 ≠ p.2}
  have ex (p : U) : ∃ ν, z (e p.val.1) ν ≠ z (e p.val.2) ν := by
    by_contra! bad
    exact p.property (e.injective (inj (funext bad)))
  choose f hf using ex
  obtain ⟨δ, h⟩ := bound_mu (countable_range f)
  exact ⟨δ, fun x y ne => ⟨_, h _ (mem_range_self (f := f) ⟨(x,y),ne⟩), hf ⟨(x,y),ne⟩⟩⟩

structure Aligned (c : Chart I V) (tag : V → Mu) (z : V → Mu → Mu) (δ : Mu) : Prop where
  tags : ∀ i j x, tag (c.single i x) = tag (c.single j x)
  common : ∀ i j x ν, ν < δ → z (c.single i x) ν = z (c.single j x) ν
  diff : ∀ i x y, x ≠ y → ∃ ν < δ, z (c.single i x) ν ≠ z (c.single i y) ν

theorem align (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (big : ℵ₁ < #I)
    (tag : V → Mu) (z : V → Mu → Mu) (inj : Injective z) :
    ∃ (J : Type) (f : J ↪ I) (δ : Mu), ℵ₁ < #J ∧ (c.sub f).Aligned tag z δ := by
  choose height sep using fun i => separates (c.single i) inj
  obtain ⟨s, _, large, eq⟩ := Delta.thin aleph0_lt_aleph_one.le (univ : Set I)
    (by rwa [mk_univ]) height (le_of_eq (mk_ord_toType _))
  obtain ⟨i₀,h₀⟩ : s.Nonempty := by
    by_contra! h
    simp [h] at large
  let δ := height i₀
  let _ := mu_initial δ
  let D := c.Single ⊕ (c.Single × {ν : Mu // ν < δ})
  let record (i : I) : D → Mu := Sum.elim (fun x => tag (c.single i x))
    (fun x => z (c.single i x.1) x.2.val)
  obtain ⟨t, sub, sz, same⟩ := Delta.thin aleph0_lt_aleph_one.le s large record
    (mu_functions ch D)
  let f : t ↪ I := Embedding.subtype _
  refine ⟨t, f, δ, sz, ?_, ?_, ?_⟩
  · intro i j x
    erw [single_sub, single_sub]
    exact congrFun (same _ i.property _ j.property) (Sum.inl x)
  · intro i j x ν hν
    erw [single_sub, single_sub]
    exact congrFun (same _ i.property _ j.property) (Sum.inr (x,⟨ν,hν⟩))
  · intro i x y ne
    erw [single_sub, single_sub]
    obtain ⟨ν,hν,h⟩ := sep (f i) x y ne
    exact ⟨ν,hν.trans_eq (eq _ (sub i.property) _ h₀),h⟩

variable {tag : V → Mu} {z : V → Mu → Mu} {δ : Mu}

def list (i : I) (l : c.L) : V := c.coord (.inr (i,l))

theorem list_inj (i : I) : Injective (c.list i) :=
  fun _ _ e => congrArg Prod.snd (Sum.inr.inj (c.coord.injective e))

theorem list_disjoint {i j : I} (ne : i ≠ j) (l m : c.L) :
    c.list i l ≠ c.list j m := fun e =>
  ne (congrArg Prod.fst (Sum.inr.inj (c.coord.injective e)))

def Good (tag : V → Mu) (z : V → Mu → Mu) (a : Fin 3 ↪ I) : Prop :=
  ∀ l, Free (Tags.G (tag (c.list (a 0) l))) z
    (c.list (a 0) l) (c.list (a 1) l) (c.list (a 2) l)

theorem represent (a : Fin 3 ↪ I) (x : c.Triple) :
    ∃ k, c.triple a x = c.single (a k) (c.pos x) := by
  rcases x with x | ⟨k,l⟩
  · exact ⟨0, rfl⟩
  · exact ⟨k, rfl⟩

variable {c} (h : c.Aligned tag z δ)

include h in
theorem Aligned.prefix (a : Fin 3 ↪ I) (i : I) (x : c.Triple) (ν) (lt : ν < δ) :
    z (c.triple a x) ν = z (c.single i (c.pos x)) ν := by
  obtain ⟨k, eq⟩ := c.represent a x
  rw [eq]
  exact h.common _ _ _ _ lt

include h in
theorem Aligned.same_tag (a : Fin 3 ↪ I) (i : I) (x : c.Triple) :
    tag (c.triple a x) = tag (c.single i (c.pos x)) := by
  obtain ⟨k, eq⟩ := c.represent a x
  rw [eq]
  exact h.tags _ _ _

include h in
theorem Aligned.numbered {a : Fin 3 ↪ I} (good : c.Good tag z a) :
    Labels.Numbered c.pos tag z δ (c.triple a) := by
  constructor
  · intro x y ne
    obtain ⟨ν, lt, no⟩ := h.diff (a 0) _ _ ne
    exact ⟨ν, lt, by rw [h.prefix a (a 0) x ν lt, h.prefix a (a 0) y ν lt]; exact no⟩
  · intro x y u dist eqy equ
    have d : Distinct (c.triple a x) (c.triple a y) (c.triple a u) :=
      ⟨(c.triple a).injective.ne dist.1, (c.triple a).injective.ne dist.2.1,
        (c.triple a).injective.ne dist.2.2⟩
    rw [h.same_tag a (a 0) x]
    rcases x with x | ⟨k,l⟩
    · cases y <;> simp [pos] at eqy
      exact (dist.1 (congrArg Sum.inl eqy)).elim
    · have mem (w : c.Triple) (eq : Sum.inr l = c.pos w) :
          c.triple a w ∈ ({c.list (a 0) l, c.list (a 1) l, c.list (a 2) l} : Set V) := by
        rcases w with w | ⟨b,m⟩
        · cases eq
        · have e : l = m := Sum.inr.inj eq
          subst m
          have cases' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
          rcases cases' with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      exact (symmetricFree (symmetricG _) z).reorder (good l) d
        (mem _ rfl) (mem _ eqy) (mem _ equ)

include h in
theorem Aligned.identical (inj : Injective z) {a b : Fin 3 ↪ I}
    (ga : c.Good tag z a) (gb : c.Good tag z b)
    (s : Set c.Triple) (hs : s.ncard = 3) :
    Labels.label tag z (c.triple a '' s) = Labels.label tag z (c.triple b '' s) :=
  (h.numbered ga).preserve (h.numbered gb) inj inj
    (fun x => (h.same_tag a (a 0) x).trans (h.same_tag b (a 0) x).symm)
    (fun x ν lt => (h.prefix a (a 0) x ν lt).trans (h.prefix b (a 0) x ν lt).symm) hs

end Chart
end Continuum
