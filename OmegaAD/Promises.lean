import OmegaAD.Ancestor

/-! A requirement is a set of rationally labelled tuples. Different
promises in one condition are allowed different positive dimensions.
The word and requirement operations work over arbitrary branch sets. -/
noncomputable section
namespace OmegaAD.Spec
open Set OmegaAD.Tree
variable {X Y Z : Type} {T : Ground}

structure Word (X : Type) where
  n : ℕ
  node : Fin n → X
  price : Fin n → ℚ

instance [Countable X] : Countable (Word X) := by
  let f : (Σ n : ℕ, (Fin n → X) × (Fin n → ℚ)) → Word X :=
    fun a => ⟨a.1,a.2.1,a.2.2⟩
  exact Function.Surjective.countable (f := f) fun w => ⟨⟨w.n,w.node,w.price⟩,rfl⟩

namespace Word
variable {w : Word X}

def map (g : X → Y) (w : Word X) : Word Y := ⟨w.n,g ∘ w.node,w.price⟩

theorem map_comp (f : X → Y) (g : Y → Z) (w : Word X) :
    map g (map f w) = map (g ∘ f) w := rfl

theorem map_congr {f g : X → Y} (h : ∀ i, f (w.node i) = g (w.node i)) :
    map f w = map g w := by
  unfold map
  rw [show f ∘ w.node = g ∘ w.node from funext h]

def Avoids (w : Word X) (s : Set X) := ∀ i, w.node i ∉ s
def Above (w : Word X) (f : X → ℚ) := ∀ i, f (w.node i) < w.price i
def Legal (a : I) (w : Word ℕ) := ∀ i, Label a (w.node i)

theorem back {f : X → Y} {s : Set X} (h : (map f w).Avoids (f '' s)) : w.Avoids s :=
  fun i m => h i (mem_image_of_mem _ m)

theorem compose {f : X → Y} {g : Y → ℚ} : (map f w).Above g ↔ w.Above (g ∘ f) := Iff.rfl

theorem project {w : Word ℕ} {a b c : I} (l : a ≤ b) (k : b ≤ c) (h : w.Legal c) :
    map (T.anc a b) (map (T.anc b c) w) = map (T.anc a c) w :=
  map_congr (f := T.anc a b ∘ T.anc b c) (fun i => T.anc_comp l k (h i))

end Word

abbrev Req (X : Type) := Set (Word X)

def Dispersed (H : Req X) := ∀ s : Set X, s.Finite → ∃ w ∈ H, w.Avoids s
def Fulfills (H : Req X) (f : X → ℚ) :=
  ∀ s : Set X, s.Finite → ∃ w ∈ H, w.Avoids s ∧ w.Above f

theorem Fulfills.lower {H : Req X} {f g : X → ℚ} (h : Fulfills H f)
    (d : ∀ w ∈ H, ∀ i, g (w.node i) ≤ f (w.node i)) : Fulfills H g := by
  intro s u
  obtain ⟨w,m,a,b⟩ := h s u
  exact ⟨w,m,a,fun i => (d w m i).trans_lt (b i)⟩

theorem lift_req {H : Req X} {f : X → Y} {g : Y → ℚ}
    (h : Fulfills (Word.map f '' H) g) (s : Set X) (u : s.Finite) :
    ∃ w ∈ H, w.Avoids s ∧ w.Above (g ∘ f) := by
  obtain ⟨_,⟨w,m,rfl⟩,v,a⟩ := h _ (u.image f)
  exact ⟨w,m,Word.back v,a⟩

structure Promise (T : Ground) where
  start : I
  dim : ℕ
  pos : 0 < dim
  family : I → Set (Req ℕ)
  blank : ∀ a < start, family a = ∅
  small : ∀ a, (family a).Countable
  live : ∀ a ≥ start, (family a).Nonempty
  disperses : ∀ a H, H ∈ family a → Dispersed H
  shape : ∀ a H, H ∈ family a → ∀ w ∈ H, w.n = dim ∧ w.Legal a ∧ Function.Injective w.node
  coherent : ∀ a b, start ≤ a → a ≤ b →
    (fun H => Word.map (T.anc a b) '' H) '' family b = family a

theorem Promise.down (Γ : Promise T) {a b : I} {H : Req ℕ}
    (u : H ∈ Γ.family b) (d : Γ.start ≤ a) (l : a ≤ b) :
    Word.map (T.anc a b) '' H ∈ Γ.family a := by
  rw [← Γ.coherent a b d l]
  exact mem_image_of_mem (fun v => Word.map (T.anc a b) '' v) u

end OmegaAD.Spec
