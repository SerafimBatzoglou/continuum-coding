module

public import Continuum.BooleanRows
public import Continuum.BooleanProjections

/-! # The missing-tag bound precedes all Boolean colorings at a product level -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

open Cardinal Exclusion Tags
variable {j : Mu} {X Y : Type} {tag : V → Mu} {z : V → Mu → Mu}

def Blocked (j : Mu) (x : Kappa → Real P) :=
  ∃ β : Mu, Labels.zero < β ∧
    ∀ (color : Kappa → Mu → Value P) (p : P),
    (∀ a, (⨆ v, color a v).atCond p) →
      ∃ r ≤ p, CopyAt (Presentation.K (rep j)) (edges x β) color r

theorem block_level (groups : Supplies j tag z) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inj : Function.Injective z) (x : Kappa → Real (Level (Labels.label tag z) X Y)) :
    Blocked j x := by
  have big : ℵ₁ < #Kappa := by
    rw [show #Kappa = ℵ_ 2 from mk_ord_toType _]
    exact aleph_lt_aleph.mpr (by simp)
  obtain ⟨β,pos,sched⟩ := after_regular groups ch big inj (pack ∘ x) (fun _ => pack_regular _)
  refine ⟨β,pos,?_⟩
  intro c p full
  choose q qp v dec using fun a => (some_at ..).mp (full a) p le_rfl
  obtain ⟨s⟩ := sched (fun a => (v a,Labels.zero)) q
  let i := s.Y (Hub.c,0)
  exact ⟨q i,qp i,row_copy s (s.below _ _) dec (fun _ _ _ h => bound_forces_low h)⟩

theorem incompatible {x : Kappa → Real P} [Nonempty P] (h : Blocked j x) : ¬ Witness j x := by
  obtain ⟨β,_,bad⟩ := h
  rintro ⟨t,ht,colors⟩
  obtain ⟨c,avoid⟩ := colors β
  let l := fun a i => Value.const P (c a = i)
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨r,_,v,f,full,same,inj,edge⟩ := bad l p
    (fun a => (some_at ..).mpr fun q _ => ⟨q,le_rfl,c a,rfl⟩)
  obtain ⟨g,hg,maps⟩ := universal_ordinal.mpr ht
  apply avoid r
  refine ⟨f ∘ g,fun a => full (g a),?_,?_⟩
  · intro a b i k q qr hi hk
    exact ⟨hg.eq_iff.symm.trans (inj _ _ _ _ _ qr hi hk),
      (show c i = v from same _ _ _ qr hi).trans (show c k = v from same _ _ _ qr hk).symm⟩
  · exact fun a b w i k l q qr e => edge _ _ _ i k l q qr (maps a b w e)

def first (L : Set V → RealCode) (X Y : Type) : Projection (Level L X Y) (Q L) where
  proj p := p.1.1
  mono _ _ h := h.1.1
  lift p q h := ⟨((q,p.1.2),p.2),⟨⟨h,le_rfl⟩,le_rfl⟩,le_rfl⟩

/-- Exactness of this typed witness notion, assuming the ground supply of rows.
This theorem is about a single product level. -/
theorem exact_level (S : Set Mu) (X Y : Type) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inj : Function.Injective z) (small : ∀ δ, ∃ c : V → Mu, PrefixColors z δ c)
    (present : ∀ i ∈ S, ∃ f : Kappa ↪ V, ∀ a, tag (f a) = i)
    (missing : ∀ i ∉ S, Supplies i tag z) :
    {i | ∃ x : Kappa → Real (Level (Labels.label tag z) X Y), Witness i x} = S := by
  ext i
  constructor
  · rintro ⟨x,h⟩
    exact by_contra fun hi => incompatible (block_level (missing i hi) ch inj x) h
  · intro hi
    obtain ⟨f,hf⟩ := present i hi
    exact ⟨_,after inj small f hf (first _ X Y)⟩

end Continuum.BooleanTest
end
