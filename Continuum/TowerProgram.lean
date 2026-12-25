module

public import Continuum.TowerKey

/-! # The one existential formula for the recursive graph -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal

variable {m i : ℕ}

namespace Syntax
open Language Template
variable {Γ : Type 1} {C : Context m Γ}

theorem key_onto (h : 1 ≤ m) (s : Set (Points 1)) :
    ∃ a : V m, Checks.Subset mem a (carrier h) ∧ (Codec.ordinal (mono h)).view a = s := by
  let o := Codec.ordinal (mono h)
  obtain ⟨a,ha⟩ := collect (fun x : s => o.val x.val)
    ((mk_subtype_le _).trans o.small)
  refine ⟨a,?_,Set.ext fun x => (ha (o.val x)).trans ?_⟩
  · intro y hy
    obtain ⟨u,rfl⟩ := (ha y).mp hy
    exact (Codec.member (mono h) _).mpr ⟨_,rfl⟩
  · constructor
    · rintro ⟨u,e⟩
      exact o.inj e ▸ u.property
    · exact fun hx => ⟨⟨x,hx⟩,rfl⟩

def bit (m : ℕ) (s : Bool) := nat (height := m) s.toNat

theorem bit_false : (bit m false).val = ∅ := by
  change (↑(0 : ℕ) : Ordinal.{0}).toZFSet = _
  rw [Nat.cast_zero,Ordinal.toZFSet_zero]

theorem bit_true : (bit m true).val = {∅} := by
  change (↑(1 : ℕ) : Ordinal.{0}).toZFSet = _
  rw [Nat.cast_one,← zero_add 1,Ordinal.toZFSet_add_one,Ordinal.toZFSet_zero]
  rfl

theorem bit_iff (d : Bool) : UnitBit mem (bit m d) ↔ d = true := by
  rw [unit_iff]
  cases d <;> simp [bit_false,bit_true]
  intro h
  have a : (∅ : ZFSet.{0}) ∈ (∅ : ZFSet.{0}) := by
    conv => lhs; rw [h]
    exact ZFSet.mem_singleton.mpr rfl
  exact ZFSet.notMem_empty _ a

theorem bit_inj : Function.Injective (bit m) := by
  intro a b h
  have e : a.toNat = b.toNat := nat_inj h
  cases a <;> cases b <;> simp_all

def bitCode (d : Γ → Bool) (D : C.Ref (fun γ => bit m (d γ))) :
    C.Bounded (fun γ => d γ = true) :=
  ⟨unitBit D.slot,fun γ => by rw [unit_eval,D.valid,bit_iff]⟩

variable {n : ℕ} {Γ : Type 1} {C : Context (n+1) Γ}

def program (h : 2 ≤ n+1) (c : Cards C) (b : Γ → Index (n+1))
    (w : C.Term (fun γ => idx (b γ))) {x : Γ → V (n+1)} (X : C.Ref x)
    (d : Γ → Bool) (D : C.Ref (fun γ => bit (n+1) (d γ))) :
    C.Code (fun γ => Tower.Graph E (b γ) (view (x γ)) (d γ)) := by
  have l : 1 ≤ n+1 := by omega
  let R := Tables.Rep (le_refl (base (n+1)))
  let a := C.last id
  let t : Cards (C.bind id) := fun i v => (c i v).up id
  let p := Tables.Named.fresh (C.bind id) (le_refl (base (n+1)))
  let u := Cards.extend t R
  let ok := (a.subset (t _ l)).code
  let key := select h t a
  let S := supply n le_rfl u (a.extend R) p
  let D' := (D.up id).extend R
  let g := sides u p (fun z => b z.1.1) ((w.up id).extend R)
    ((X.up id).extend R) (fun z => d z.1.1) (bitCode (C := (C.bind id).extend R) (fun z => d z.1.1) D')
  let o := Codec.ordinal (mono l)
  let rest := Tables.someTable le_rfl (t _ le_rfl)
    (fun z P => Supply (o.view z.2) n P ∧ Sides P (b z.1) (view (x z.1)) (d z.1))
    (S.and g)
  refine (Context.any (ok.and (key.and rest))).congr ?_
  intro γ
  constructor
  · exact fun ⟨z,_,hz⟩ => ⟨o.view z,hz⟩
  · rintro ⟨s,hs⟩
    obtain ⟨z,hz,rfl⟩ := key_onto l s
    exact ⟨z,hz,hs⟩

end Syntax
end Continuum.FiniteHeight.Tower
end
