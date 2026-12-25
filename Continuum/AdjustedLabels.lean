import Continuum.LocalArrayLabels

/-! # The actual labels from the prepared key and the independent array -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V : Type} [Preorder P] [Preorder R] {p q : P}
  {a : A (V × Mu)} {s : Set V} {z w : V → Mu → Mu}
  {x y u : V}

variable {m : ℕ} {t : Rows m P} {π : Projection P (A Data)} {v : Vertices} {i j : Mu}

def index : Index (height 1) ↪ Iteration.Label := Packing.lift Grove.one_eq.le

def tag (j : Index (height 1)) (b : Bool) := addressTag (index j) b

theorem tag_unique {j k : Index (height 1)} {b c : Bool} (e : tag j b = tag k c) :
    j = k ∧ b = c :=
  ⟨index.injective (tag_inj e).1,(tag_inj e).2⟩

def marked (t : Rows m P) (v : Vertices) (i : Mu) :=
  ⨆ b : {b : Bool // tag v.1 b = i}, lit (t.key v.1) b.val

theorem marked_at :
    (marked t v i).atCond p ↔ ∃ b, tag v.1 b = i ∧ (lit (t.key v.1) b).atCond p := by
  unfold marked
  rw [some_at]
  constructor
  · intro h
    obtain ⟨_,_,b,_⟩ := h p le_rfl
    refine ⟨b,b.property,Value.regular _ fun q l => ?_⟩
    obtain ⟨r,k,c,m⟩ := h q l
    rw [(tag_unique (b.property.trans c.property.symm)).2]
    exact ⟨r,k,m⟩
  rintro ⟨b,e,h⟩ q l
  exact ⟨q,le_rfl,⟨b,e⟩,Value.down _ l h⟩

theorem marked_unique (a : (marked t v i).atCond p) (b : (marked t v j).atCond p) : i = j := by
  obtain ⟨d,rfl,g⟩ := marked_at.mp a
  obtain ⟨e,rfl,h⟩ := marked_at.mp b
  exact congrArg _ (lit_unique g h)

def codes (π : Projection P (A Data)) (t : Rows m P) : LabelsAt P Vertices :=
  fun S n => ⨆ f : Vertices → Mu, (⨅ v : S, marked t v (f v)) ⊓ pull π (localLabels f S n)

theorem codes_at {S : Set Vertices} {f : Vertices → Mu}
    (known : ∀ v ∈ S, (marked t v (f v)).atCond p) (n : ℕ) :
    (codes π t S n).atCond p ↔ (localLabels f S n).atCond (π.proj p) := by
  unfold codes
  rw [some_at]
  constructor
  · intro h
    change (pull π (localLabels f S n)).atCond p
    apply Value.regular
    intro q l
    obtain ⟨r,k,u,a,b⟩ := h q l
    have e : EqOn f u S := fun v m =>
      marked_unique (Value.down _ (k.trans l) (known v m)) ((all_at ..).mp a ⟨v,m⟩)
    rw [local_congr e]
    exact ⟨r,k,b⟩
  intro h q l
  exact ⟨q,le_rfl,f,(all_at ..).mpr fun v => Value.down _ l (known _ v.property),
    Value.down (localLabels f S n) (π.mono l) h⟩

def array (P : Type) [Preorder P] : Projection (Order P Data) (A Data) where
  proj p := p.2
  mono _ _ h := h.2
  lift a q l := ⟨(a.1,q),⟨le_rfl,l⟩,le_rfl⟩

theorem vertex_bound (m : ℕ) : #Vertices ≤ width (m+2) :=
  (mk_le_of_injective (f := fun v : Vertices => (v,Labels.zero))
    (fun _ _ e => congrArg Prod.fst e)).trans (data_size m)

theorem move_key (σ : Projection R P) (t : Rows m P) (j : Index (height 1)) :
    (t.move σ).key j = pull σ (t.key j) := by
  by_cases h : ∃ z, triple 0 z = j
  · obtain ⟨⟨u,v,c⟩,rfl⟩ := h
    rw [Rows.key_at,Rows.key_at]
    rfl
  simp only [Rows.key,Function.extend_apply' _ _ _ h]
  exact Value.ext fun _ => Iff.rfl

end Continuum.Preparation.Batch.Arrays
end
