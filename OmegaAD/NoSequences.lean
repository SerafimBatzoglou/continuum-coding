import OmegaAD.CSBook
import Neutral.Freeze

/-! Countable distributivity gives simultaneous decisions of
ground-valued names below any cone. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Cardinal Value Set Neutral.Adjust
variable {P X Y : Type} [Preorder P] {p : P}

theorem over (h : Spec.Joint P) [Countable X] (D : X → P → Prop)
    (dense : ∀ x q, q ≤ p → ∃ r ≤ q, D x r)
    (down : ∀ x q r, r ≤ q → D x q → D x r) :
    ∃ q ≤ p, ∀ x, D x q := by
  let V (x : X) (q : P) := (q ≤ p ∧ D x q) ∨ ¬ Compatible q p
  have a (x) (q) : ∃ r ≤ q, V x r := by
    by_cases c : Compatible q p
    · obtain ⟨u,k,j⟩ := c
      obtain ⟨r,e,m⟩ := dense x u j
      exact ⟨r,e.trans k,Or.inl ⟨e.trans j,m⟩⟩
    exact ⟨q,le_rfl,Or.inr c⟩
  have b : ∀ x q r, r ≤ q → V x q → V x r := by
    rintro x q r e (⟨k,m⟩|n)
    · exact Or.inl ⟨e.trans k,down _ _ _ e m⟩
    · exact Or.inr fun ⟨s,l,g⟩ => n ⟨s,l.trans e,g⟩
  obtain ⟨q,k,u⟩ := h X V a b p
  exact ⟨q,k,fun x => ((u x).resolve_right fun n => n ⟨q,le_rfl,k⟩).2⟩

theorem old (h : Spec.Joint P) : Old P ℵ₁ := by
  intro X l Y f p t
  let _ : Countable X := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp l)
  obtain ⟨q,k,w⟩ := over h (p := p) (fun i r => ∃ y, (f i y).atCond r)
    (fun i => (some_at ..).mp (t i)) (fun _ _ _ b ⟨y,u⟩ => ⟨y,Value.down _ b u⟩)
  choose g a using w
  exact ⟨q,k,g,a⟩

theorem decides (h : Spec.Joint P) : Decides P ℵ₁ := by
  intro X l f p
  let _ : Countable X := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp l)
  obtain ⟨q,k,w⟩ := h X (fun x r => (f x).atCond r ∨ ((f x)ᶜ).atCond r)
    (fun x => casesAt (f x)) (fun _ _ _ e => Or.imp (Value.down _ e) (Value.down _ e)) p
  refine ⟨q,k,{i | (f i).atCond q},?_⟩
  intro i r b
  exact ⟨fun u => (w i).resolve_right (fun n => n r b u),Value.down _ b⟩


abbrev Quiet (P : Type) [Preorder P] := Old P ℵ₁

theorem values (h : Quiet P) [Countable X] (v : X → Value P) (p : P) :
    ∃ q ≤ p, ∀ x, (v x).atCond q ∨ ((v x)ᶜ).atCond q := by
  let f (i : X) (b : Bool) := if b then v i else (v i)ᶜ
  have t (i) : (⨆ b, f i b).atCond p := by
    apply (some_at ..).mpr
    intro r _
    obtain ⟨s,l,m|m⟩ := casesAt (v i) r
    · exact ⟨s,l,true,m⟩
    · exact ⟨s,l,false,m⟩
  obtain ⟨q,k,g,d⟩ := h X (mk_le_aleph0.trans_lt aleph0_lt_aleph_one) Bool f p t
  refine ⟨q,k,fun x => ?_⟩
  have i := d x
  cases e : g x
  · rw [e] at i
    exact Or.inr i
  · rw [e] at i
    exact Or.inl i

theorem names (h : Quiet P) [Countable X] (f : X → Neutral.Long.Mix.Name P Y) (p : P) :
    ∃ q ≤ p, ∃ g : X → Y, ∀ i, ((f i).val (g i)).atCond q :=
  h X (mk_le_aleph0.trans_lt aleph0_lt_aleph_one) Y (fun i => (f i).val) p
    (fun i => (some_at ..).mpr fun q _ => (f i).total q)

end OmegaAD.CS
