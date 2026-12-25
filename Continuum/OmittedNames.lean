import Continuum.UniversalNames
import Continuum.TestValues

/-! # Simultaneous approximation of the presentation and the copy -/

noncomputable section
namespace Continuum.BooleanTest.Universal
open SmallName Value Language Source Presentation Presented

variable {P X : Type} [Preorder P] {p q r : P} {t : ℕ → Value P}
    {D : Triples X} {f : ℕ → X → Value P} {u : Seq}

/-- Ground reflection for a fixed target. The real in the conclusion
need not be the real named by t. The inputs have a common approximation
in which the isomorphism and the embedding are both genuine maps. -/
theorem reflect (x₀ : X) (h : Embeds p t D f) (F : PermutationAt p) (a : Reads F u t) :
    ∃ v : Seq, IsoCode v u ∧ Copy (pattern v) D := by
  let R (i : ℕ) (q : P) := ∃ j k, (F.graph i j).atCond q ∧ (F.graph k i).atCond q
  have dense (i : ℕ) (q : P) (l : q ≤ p) : ∃ z ≤ q, R i z := by
    obtain ⟨s,k,m,e⟩ := (some_at ..).mp (F.total i) q l
    obtain ⟨r,d,n,g⟩ := (some_at ..).mp (F.onto i) s (k.trans l)
    exact ⟨r,d.trans k,m,n,Value.down _ d e,g⟩
  have mono : ∀ i v z, z ≤ v → R i v → R i z := by
    rintro _ _ _ l ⟨j,k,e,b⟩
    exact ⟨j,k,Value.down _ l e,Value.down _ l b⟩
  obtain ⟨w,dec,d⟩ := h.trace_with x₀ le_rfl R dense mono
  choose x y m n using d
  have pair (i j) : i = y j ↔ x i = j :=
    F.bij _ (w.below (max i j)) _ _ _ _
      (Value.down _ (dec (le_max_left _ _)) (m i)) (Value.down _ (dec (le_max_right _ _)) (n j))
  let e : Equiv.Perm ℕ := ⟨x,y,fun i => ((pair i (x i)).mpr rfl).symm,
    fun j => (pair (y j) j).mp rfl⟩
  refine ⟨w.real,⟨e,?_⟩,w.map,w.injective h le_rfl,w.maps h le_rfl⟩
  intro i j
  let k := i+j+Cantor.pair i j
  exact lit_unique (w.bits k _ (by unfold k; omega)) (a _ (w.below k) i j _ _
    (Value.down _ (dec (show i ≤ k by unfold k; omega)) (m i))
    (Value.down _ (dec (show j ≤ k by unfold k; omega)) (m j)))

theorem avoid {i : Mu} {g : ℕ → Mu → Value P}
    (F : PermutationAt p) (a : Reads F (Tags.rep i) t) : ¬ Embeds p t (Tags.G i) g := by
  intro h
  obtain ⟨v,e,c⟩ := reflect i h F a
  exact Tags.avoid ((Tags.represents i).congr e) c

theorem free {i : Mu} (x₀ : X) {z : X → Mu → Mu}
    (F : PermutationAt p) (a : Reads F (Tags.rep i) t) :
    ¬ Embeds p t (Free (Tags.G i) z) f := by
  intro h
  obtain ⟨v,e,c⟩ := reflect x₀ h F a
  exact Tags.avoid ((Tags.represents i).congr e) (copy_at_first_split (Tags.properG i) c)

/-- Align the existential quantifiers at the Boolean-value level.
Both sides may have different witnesses on disjoint cones. -/
def copyValue (t : ℕ → Value P) (D : Triples X) : Value P :=
  ⨆ f : ℕ → X → Value P, (⨅ i, (Eval.active t i)ᶜ ⊔ ⨆ x, f i x) ⊓
    (Eval.injection f ⊓ ⨅ i, ⨅ j, ⨅ k, ⨅ x, ⨅ y, ⨅ z,
      (Eval.edge t i j k ⊓ (f i x ⊓ (f j y ⊓ f k z)))ᶜ ⊔ Value.const P (D x y z))

theorem copy_value (t : ℕ → Value P) (D : Triples X) :
    (copyValue t D).atCond p ↔ dense p fun q => ∃ f, Embeds q t D f := by
  rw [copyValue,some_at]
  simp only [inf_at,all_at,imp_at,and_imp,Eval.injection_at,Value.const,
    dense]
  constructor
  · intro h q l
    obtain ⟨r,d,f,v,i,b⟩ := h q l
    exact ⟨r,d,f,v,i,b⟩
  · intro h q l
    obtain ⟨r,d,f,g⟩ := h q l
    exact ⟨r,d,f,g.total,g.inj,g.maps⟩

theorem universal_value (i : Mu) (t : ℕ → Value P) :
    copyValue t (K (Tags.rep i)) = ⨆ g, Eval.presentation (Tags.rep i) t g := by
  apply Value.ext
  intro p
  rw [copy_value,some_at]
  constructor
  · intro h q l
    obtain ⟨r,d,g,b⟩ := h q l
    obtain ⟨F,a⟩ := b.reads
    exact ⟨r,d,F.graph,(Eval.presentation_at ..).mpr ⟨F,rfl,a⟩⟩
  · intro h q l
    obtain ⟨r,d,g,b⟩ := h q l
    obtain ⟨F,_,a⟩ := (Eval.presentation_at ..).mp b
    exact ⟨r,d,of_reading F a⟩

end Continuum.BooleanTest.Universal
end
