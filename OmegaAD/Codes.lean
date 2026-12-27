import OmegaAD.MaskSyntax

noncomputable section
namespace OmegaAD.Pattern
open Continuum Value Forcing
variable {P : Type} [Preorder P] {p q : P} {C : Forcing.Name P}

def indexU (a : I) (n : ℕ) (i : I) := ix (nat 6) (ix a (ix (nat n) i))

def U (C : Forcing.Name P) (a : I) (n : ℕ) (i : I) := C (indexU a n i)

def maps (C : Forcing.Name P) (a : I) : Value P :=
  (⨅ n, ⨆ i, U C a n i) ⊓
  (⨅ i, (const P (i < length a))ᶜ ⊔ ⨆ n, U C a n i) ⊓
  (⨅ n, ⨅ i, (U C a n i)ᶜ ⊔ const P (i < length a))

def orderProbe (C : Forcing.Name P) (a : I) (n m : ℕ) :=
  quad C (jump a 1) (jump a 3) (jump a 4) (jump a (5 + slot n m))

def comparison (C : Forcing.Name P) (a : I) : Value P :=
  ⨅ n, ⨅ m, ⨅ i, ⨅ j, (U C a n i ⊓ U C a m j)ᶜ ⊔
    ((const P ((n = m → i = j) ∧ (i = j → a = nat 0 ∨ n = m))) ⊓
      bi (orderProbe C a n m) (const P (i < j)))

def codes (C : Forcing.Name P) : Value P :=
  ⨅ a, (const P (Start a))ᶜ ⊔ (maps C a ⊓ comparison C a)

def presentation (a : I) (h : (maps C a).atCond p) : Presentation p a where
  maps q n i := (U C a n i).atCond q
  down l := Value.down _ l
  valid := by
    intro q n i l w
    exact (imp_at ..).mp ((all_at ..).mp ((all_at ..).mp h.2 n) i) q l w
  total := by
    intro q l n
    exact (some_at ..).mp ((all_at ..).mp h.1.1 n) q l
  onto := by
    intro q l i u
    have g := (imp_at ..).mp ((all_at ..).mp h.1.2 i) q l u
    exact (some_at ..).mp g q le_rfl

theorem codes_at (h : (codes C).atCond p) : Coded p (column C) slot := by
  intro a s
  have t := (imp_at ..).mp ((all_at ..).mp h a) p le_rfl s
  refine ⟨presentation a t.1,?_⟩
  intro q l n m x y u v
  have cf := t.2
  simp only [comparison,all_at,imp_at] at cf
  have f : Four (jump a 1) (jump a 3) (jump a 4) (jump a (5 + slot n m)) :=
    ⟨jump_mono a (by decide),jump_mono a (by decide),jump_mono a (by omega)⟩
  have g := (cf n m x y q l ⟨u,v⟩).2
  exact ((reads C p) q l _ _ _ _ f).symm.trans (bi_at.mp g q le_rfl)

theorem check_codes {B : Bits} {e : Table}
    (T : ∀ a b c d, Four a b c d → (index4 a b c d ∈ B ↔ Q (source e) a b c d))
    (M : ∀ a n i, indexU a n i ∈ B ↔ orders.f a n = i) :
    codes (Forcing.check P B) = ⊤ := by
  have v (a n i) (q : P) :
      (U (Forcing.check P B) a n i).atCond q ↔ orders.f a n = i := M a n i
  apply Value.ext
  intro p
  refine iff_of_true ?_ True.intro
  simp only [codes,all_at,imp_at,inf_at,maps,comparison,bi_at,v]
  intro a q _ s
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro n
    exact (some_at ..).mpr fun r _ => ⟨r,le_rfl,_,(v _ _ _ _).mpr rfl⟩
  · intro i r _ h
    obtain ⟨n,rfl⟩ := orders.onto a i h
    exact (some_at ..).mpr fun z _ => ⟨z,le_rfl,n,(v _ _ _ _).mpr rfl⟩
  · rintro n i _ _ rfl
    exact orders.valid a n
  · rintro n m i j _ _ ⟨rfl,rfl⟩
    have f : Four (jump a 1) (jump a 3) (jump a 4) (jump a (5 + slot n m)) :=
      ⟨jump_mono a (by decide),jump_mono a (by decide),jump_mono a (by omega)⟩
    refine ⟨⟨congrArg (orders.f a),fun eq => or_iff_not_imp_left.mpr
      fun nz => orders_inj s nz eq⟩,?_⟩
    intro _ _
    exact (T _ _ _ _ f).trans (ground_probe _ _ _ slot_inj s n m)

end OmegaAD.Pattern
