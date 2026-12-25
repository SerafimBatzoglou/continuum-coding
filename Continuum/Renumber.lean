module

public import Continuum.Product

/-! # Renumbering a complete suborder of the real-adding forcing -/

@[expose] public section
namespace Continuum.Q
open Set
variable {D V : Type} {l : Set D → RealCode} {L : Set V → RealCode}

def push (L : Set V → RealCode) (e : D ↪ V) (p : Q l) : Q L where
  supp := e '' p.supp
  finite := p.finite.image _
  len := p.len
  bit v n := ∃ x, e x = v ∧ p.bit x n
  inside := by
    rintro _ _ ⟨x, rfl, hit⟩
    exact ⟨mem_image_of_mem _ (p.inside hit).1, (p.inside hit).2⟩

def pull (l : Set D → RealCode) (e : D ↪ V) (p : Q L) : Q l where
  supp := e ⁻¹' p.supp
  finite := p.finite.preimage e.injective.injOn
  len := p.len
  bit x n := p.bit (e x) n
  inside := fun hit => p.inside hit

@[simp] theorem push_bit (e : D ↪ V) (p : Q l) (x : D) (n : ℕ) :
    (push L e p).bit (e x) n ↔ p.bit x n := by
  simp [push, e.injective.eq_iff]

@[simp] theorem pull_push (L : Set V → RealCode) (e : D ↪ V) (p : Q l) :
    pull l e (push L e p) = p := by
  refine Q.ext (preimage_image_eq _ e.injective) rfl ?_
  funext x n
  exact propext (push_bit (L := L) e p x n)

theorem push_pull (l : Set D → RealCode) (e : D ↪ V) (p : Q L)
    (sub : p.supp ⊆ range e) : push L e (pull l e p) = p := by
  refine Q.ext (image_preimage_eq_of_subset sub) rfl ?_
  funext v n
  apply propext
  constructor
  · rintro ⟨x, rfl, hit⟩
    exact hit
  · intro hit
    obtain ⟨x, hx⟩ := sub (p.inside hit).1
    exact ⟨x, hx, show p.bit (e x) n by rwa [hx]⟩

def Preserves (l : Set D → RealCode) (L : Set V → RealCode) (e : D ↪ V) : Prop :=
  ∀ s : Set D, s.ncard = 3 → l s = L (e '' s)

variable {e : D ↪ V}

theorem Preserves.pull_mono (ok : Preserves l L e) : Monotone (pull (L := L) l e) := by
  intro p q le
  refine ⟨preimage_mono le.sub, le.longer, fun x hx => le.same _ hx, ?_⟩
  intro s hs sub n hn hit
  rw [ok s hs]
  apply le.allowed _ ((ncard_image_of_injective _ e.injective).trans hs)
    (image_subset_iff.mpr sub) _ hn
  rintro _ ⟨x,hx,rfl⟩
  exact hit x hx

theorem Preserves.push_mono (ok : Preserves l L e) : Monotone (push (l := l) L e) := by
  intro p q le
  refine ⟨image_mono le.sub, le.longer, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ n hn
    rw [push_bit, push_bit]
    exact le.same _ hx n hn
  · intro s hs sub n hn hit
    have eq := image_preimage_eq_of_subset (sub.trans (image_subset_range _ _))
    have size : (e ⁻¹' s).ncard = 3 := by
      rw [← ncard_image_of_injective _ e.injective, eq, hs]
    rw [← eq, ← ok _ size]
    apply le.allowed _ size _ n hn
    · exact fun x hx => (push_bit e p x n).mp (hit _ hx)
    · exact (image_subset_image_iff e.injective).mp (by rw [eq]; exact sub)

abbrev Restricted (L : Set V → RealCode) (e : D ↪ V) :=
  {p : Q L // p.supp ⊆ range e}

def Preserves.iso (ok : Preserves l L e) : Q l ≃o Restricted L e where
  toFun p := ⟨push L e p, image_subset_range _ _⟩
  invFun p := pull l e p.val
  left_inv := pull_push L e
  right_inv p := Subtype.ext (push_pull l e _ p.property)
  map_rel_iff' := by
    intro p q
    constructor
    · intro h
      simpa only [pull_push] using ok.pull_mono (show push L e p ≤ push L e q from h)
    · exact fun h => ok.push_mono h

/-- A finite code independent of the labels. -/
theorem bits_finite (p : Q L) : {x : V × ℕ | p.bit x.1 x.2}.Finite :=
  (p.finite.prod (finite_lt_nat p.len)).subset fun _ hx => p.inside hx

abbrev Description (V : Type) := Finset V × ℕ × Finset (V × ℕ)

noncomputable def describe (p : Q L) : Description V :=
  (p.finite.toFinset, p.len, p.bits_finite.toFinset)

theorem describe_injective : Function.Injective (describe (L := L)) := by
  intro p q h
  simp only [describe, Prod.mk.injEq] at h
  refine Q.ext ?_ h.2.1 ?_
  · rw [← p.finite.coe_toFinset, ← q.finite.coe_toFinset, h.1]
  · funext v n
    have eq := congrArg (fun s : Finset (V × ℕ) => (v,n) ∈ s) h.2.2
    simpa using eq

instance [Countable V] : Countable (Q L) := describe_injective.countable

open Cardinal

theorem size [Infinite V] : #(Q L) ≤ #V := by
  have inf := aleph0_le_mk V
  apply (mk_le_of_injective describe_injective).trans
  unfold Description
  simp only [mk_prod, mk_finset_of_infinite, mk_nat, lift_id,
    Cardinal.mul_eq_left inf inf aleph0_ne_zero, Cardinal.mul_eq_right inf inf aleph0_ne_zero,
    mul_eq_self inf, le_refl]

end Continuum.Q

namespace Continuum.Cohen
open Set
variable {D V B : Type}

def pull (e : D ↪ V) (p : Cohen V B) : Cohen D B where
  val x := p.val (e x)
  fin := p.fin.preimage e.injective.injOn

noncomputable def push (e : D ↪ V) (p : Cohen D B) : Cohen V B where
  val := Function.extend e p.val (fun _ => none)
  fin := by
    apply (p.fin.image e).subset
    intro v hv
    by_cases h : ∃ x, e x = v
    · obtain ⟨x, rfl⟩ := h
      exact ⟨x, by simpa only [mem_ofPred_eq, e.injective.extend_apply] using hv, rfl⟩
    · exact (hv (Function.extend_apply' _ _ v h)).elim

@[simp] theorem push_val (e : D ↪ V) (p : Cohen D B) (x : D) :
    (push e p).val (e x) = p.val x := e.injective.extend_apply p.val (fun _ => none) x

theorem push_subset (e : D ↪ V) (p : Cohen D B) : (push e p).supp ⊆ range e := by
  intro v hv
  by_contra no
  exact hv (Function.extend_apply' p.val (fun _ => none) v no)

theorem push_mono (e : D ↪ V) : Monotone (push (B := B) e) := by
  intro p q le v hv
  obtain ⟨x,rfl⟩ := push_subset e q hv
  rw [push_val, push_val]
  exact le x (by simpa [supp] using hv)

abbrev Restricted (B : Type) (e : D ↪ V) := {p : Cohen V B // p.supp ⊆ range e}

noncomputable def iso (B : Type) (e : D ↪ V) : Cohen D B ≃o Restricted B e where
  toFun p := ⟨push e p, push_subset e p⟩
  invFun p := pull e p.val
  left_inv p := Cohen.ext (funext (push_val e p))
  right_inv p := by
    apply Subtype.ext
    apply Cohen.ext
    funext v
    by_cases h : v ∈ range e
    · obtain ⟨x,rfl⟩ := h
      exact push_val _ _ _
    · have off : p.val.val v = none := by
        by_contra hv
        exact h (p.property hv)
      exact (Function.extend_apply' (pull e p.val).val (fun _ => none) v h).trans off.symm
  map_rel_iff' := by
    intro p q
    constructor
    · intro le x hx
      change push e p ≤ push e q at le
      have mem : e x ∈ (push e q).supp := by simpa [supp] using hx
      simpa using le _ mem
    · exact fun le => push_mono e le

noncomputable def describe (p : Cohen V B) : Finset (V × Option B) := by
  classical
  exact p.fin.toFinset.image fun v => (v,p.val v)

theorem describe_mem {p : Cohen V B} {v : V} {b : Option B} :
    (v,b) ∈ describe p ↔ p.val v ≠ none ∧ p.val v = b := by
  classical
  simp [describe]

theorem describe_injective : Function.Injective (describe (V := V) (B := B)) := by
  intro p q h
  apply Cohen.ext
  funext v
  by_cases hp : p.val v = none
  · by_cases hq : q.val v = none
    · exact hp.trans hq.symm
    · have m : (v,q.val v) ∈ describe p := h.symm ▸ describe_mem.mpr ⟨hq, rfl⟩
      exact (describe_mem.mp m).2
  · have m : (v,p.val v) ∈ describe q := h ▸ describe_mem.mpr ⟨hp, rfl⟩
    exact (describe_mem.mp m).2.symm

instance [Countable V] [Countable B] : Countable (Cohen V B) := describe_injective.countable

end Continuum.Cohen

namespace Continuum
variable {D V C X F Y : Type} {l : Set D → RealCode} {L : Set V → RealCode}

abbrev Level (L : Set V → RealCode) (X Y : Type) :=
  (Q L × Cohen X Bool) × Cohen Y ℕ

abbrev LevelPart (L : Set V → RealCode) (e : D ↪ V) (a : C ↪ X) (b : F ↪ Y) :=
  (Q.Restricted L e × Cohen.Restricted Bool a) × Cohen.Restricted ℕ b

noncomputable def levelIso {e : D ↪ V} (ok : Q.Preserves l L e) (a : C ↪ X) (b : F ↪ Y) :
    Level l C F ≃o LevelPart L e a b :=
  (ok.iso.prodCongr (Cohen.iso _ a)).prodCongr (Cohen.iso _ b)

theorem countable_part [Countable D] [Countable C] [Countable F] {e : D ↪ V}
    (ok : Q.Preserves l L e) (a : C ↪ X) (b : F ↪ Y) :
    Countable (LevelPart L e a b) :=
  (levelIso ok a b).symm.injective.countable

end Continuum
