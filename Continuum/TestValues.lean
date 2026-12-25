module

public import Continuum.PresentationBits

/-! # A Boolean value for the entire combinatorial test E

All quantifiers over relations range over Boolean graphs. In particular
the presentation word, the isomorphism, the coloring and potential
copies are allowed to be new. The finite source rules are evaluated
on the bits of the word itself.
-/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest.Eval
open Value Language Source Presented

variable {P : Type} [Preorder P] {p q : P} {I J : Type}

def injection (g : I → J → Value P) : Value P :=
  ⨅ a, ⨅ b, ⨅ i, ⨅ j, (g a i ⊓ g b j)ᶜ ⊔ Value.const P (a = b ↔ i = j)

theorem injection_at (g : I → J → Value P) :
    (injection g).atCond p ↔ ∀ a b i j q, q ≤ p →
      (g a i).atCond q → (g b j).atCond q → (a = b ↔ i = j) := by
  simp only [injection,all_at,imp_at,inf_at,and_imp,Value.const]

def presentation (u : Seq) (t : ℕ → Value P) (g : ℕ → ℕ → Value P) : Value P :=
  (⨅ a, ⨆ i, g a i) ⊓ ((⨅ i, ⨆ a, g a i) ⊓ (injection g ⊓
    ⨅ a, ⨅ b, ⨅ i, ⨅ j, (g a i ⊓ g b j)ᶜ ⊔ lit (t (Cantor.pair a b)) (u (Cantor.pair i j))))

theorem presentation_at (u : Seq) (t : ℕ → Value P) (g : ℕ → ℕ → Value P) :
    (presentation u t g).atCond p ↔ ∃ F : PermutationAt p, F.graph = g ∧ Reads F u t := by
  simp only [presentation,inf_at,all_at,injection_at,imp_at,and_imp]
  constructor
  · rintro ⟨total,onto,inj,rel⟩
    exact ⟨⟨g,total,onto,fun q l a i b j => inj a b i j q l⟩,rfl,
      fun q l a b i j => rel a b i j q l⟩
  · rintro ⟨F,rfl,h⟩
    exact ⟨F.total,F.onto,fun a b i j q l => F.bij q l a i b j,
      fun a b i j q l => h q l a b i j⟩

def coloring (c : Kappa → Mu → Value P) : Value P :=
  (⨅ a, ⨆ v, c a v) ⊓
    (⨅ a, ⨅ v, ⨅ w, (c a v ⊓ c a w)ᶜ ⊔ Value.const P (v = w))

theorem coloring_at (c : Kappa → Mu → Value P) :
    (coloring c).atCond p ↔ Colors c p := by
  simp only [coloring,inf_at,all_at,imp_at,and_imp,Value.const,Colors]

def active (t : ℕ → Value P) (a : ℕ) :=
  evaluate t {depth a} fun w => Block.Active (serial w) a

def edge (t : ℕ → Value P) (a b c : ℕ) :=
  evaluate t {depth a,depth b,depth c} fun w => Block.Edge (serial w) (pattern w) a b c

variable (t : ℕ → Value P) (low : Kappa → Kappa → Kappa → Value P)
  (c : Kappa → Mu → Value P)

def embedding (v : Mu) (f : ℕ → Kappa → Value P) : Value P :=
  (⨅ a, (active t a)ᶜ ⊔ ⨆ i, f a i) ⊓
    ((⨅ a, ⨅ i, (f a i)ᶜ ⊔ c i v) ⊓
      (injection f ⊓
        ⨅ a, ⨅ b, ⨅ d, ⨅ i, ⨅ j, ⨅ k,
          (edge t a b d ⊓ (f a i ⊓ (f b j ⊓ f d k)))ᶜ ⊔ low i j k))

theorem embedding_at {u : Seq} {F : PermutationAt p} (h : Reads F u t) (l : q ≤ p) :
    (∃ v f, (embedding t low c v f).atCond q) ↔ NamedCopy u F low c q := by
  simp only [embedding,inf_at,all_at,imp_at,injection_at,and_imp]
  constructor
  · rintro ⟨v,f,total,same,inj,link⟩
    refine ⟨v,f,?_,same,inj,?_⟩
    · exact fun a r rq m => total a r rq ((live_iff h (rq.trans l) _).mp m)
    · exact fun a b d i j k r rq m =>
        link a b d i j k r rq ((linked_iff h (rq.trans l) _ _ _).mp m)
  · rintro ⟨v,f,total,same,inj,link⟩
    refine ⟨v,f,?_,same,inj,?_⟩
    · exact fun a r rq m => total a r rq ((live_iff h (rq.trans l) _).mpr m)
    · exact fun a b d i j k r rq m =>
        link a b d i j k r rq ((linked_iff h (rq.trans l) _ _ _).mpr m)

def avoids : Value P := (⨆ v, ⨆ f, embedding t low c v f)ᶜ

theorem avoids_at {u : Seq} {F : PermutationAt p} (h : Reads F u t) (l : q ≤ p) :
    (avoids t low c).atCond q ↔ ∀ s ≤ q, ¬ NamedCopy u F low c s := by
  constructor
  · intro m s sq copy
    obtain ⟨v,f,e⟩ := (embedding_at _ _ _ h (sq.trans l)).mpr copy
    apply m s sq
    exact le_cone.mp (le_iSup_of_le v (le_iSup_of_le f (le_cone.mpr e)))
  · intro no s sq m
    obtain ⟨r,rs,v,d⟩ := (some_at ..).mp m s le_rfl
    obtain ⟨a,ar,f,e⟩ := (some_at ..).mp d r le_rfl
    exact no a (ar.trans (rs.trans sq))
      ((embedding_at _ _ _ h (ar.trans (rs.trans (sq.trans l)))).mp ⟨v,f,e⟩)

def witness (i : Mu) (x : Kappa → Real P) (t : ℕ → Value P) (g : ℕ → ℕ → Value P) :
    Value P :=
  presentation (Tags.rep i) t g ⊓
    ⨅ δ, ⨆ c, coloring c ⊓ avoids t (edges x δ) c

theorem witness_at (i : Mu) (x : Kappa → Real P) :
    (∃ t g, (witness i x t g).atCond p) ↔ NamedWitness i x p := by
  constructor
  · rintro ⟨t,g,h,m⟩
    obtain ⟨F,_,read⟩ := (presentation_at ..).mp h
    refine ⟨F,fun δ q l => ?_⟩
    obtain ⟨r,rq,c,d,f⟩ := (some_at ..).mp ((all_at ..).mp m δ) q l
    exact ⟨r,rq,c,(coloring_at _).mp d,(avoids_at _ _ _ read (rq.trans l)).mp f⟩
  · rintro ⟨F,avoid⟩
    have read := reads_induced F (Tags.rep i)
    refine ⟨_,F.graph,(presentation_at ..).mpr ⟨F,rfl,read⟩,(all_at ..).mpr ?_⟩
    intro δ
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,rq,c,d,f⟩ := avoid δ q l
    exact ⟨r,rq,c,(coloring_at _).mpr d,(avoids_at _ _ _ read (rq.trans l)).mpr f⟩

def test (P : Type) [Preorder P] (i : Mu) : Value P :=
  ⨆ x, ⨆ t, ⨆ g, witness i x t g

theorem test_at (i : Mu) :
    (test P i).atCond p ↔ SmallName.dense p (fun q => ∃ x, NamedWitness i x q) := by
  constructor
  · intro a q l
    obtain ⟨r,rq,x,h⟩ := (some_at ..).mp a q l
    obtain ⟨s,sr,t,m⟩ := (some_at ..).mp h r le_rfl
    obtain ⟨u,us,g,b⟩ := (some_at ..).mp m s le_rfl
    exact ⟨u,us.trans (sr.trans rq),x,(witness_at ..).mp ⟨t,g,b⟩⟩
  · intro a
    apply Value.regular
    intro q l
    obtain ⟨r,rq,x,h⟩ := a q l
    obtain ⟨t,g,m⟩ := (witness_at ..).mpr h
    exact ⟨r,rq,le_cone.mp (le_iSup_of_le x
      (le_iSup_of_le t (le_iSup_of_le g (le_cone.mpr m))))⟩

theorem exact_value (i : Mu) (s : Set Mu)
    (h : ∀ p : P, (∃ x, NamedWitness i x p) ↔ i ∈ s) :
    test P i = Value.const P (i ∈ s) := by
  apply Value.ext
  intro p
  rw [test_at]
  exact ⟨fun m => by
    obtain ⟨q,_,b⟩ := m p le_rfl
    exact (h q).mp b,fun m q _ => ⟨q,le_rfl,(h q).mpr m⟩⟩

open Iteration Exclusion Cardinal in
theorem prescribed {B : Set Mu} {X I : Type} [LinearOrder I] [WellFoundedLT I]
    {z : B × Kappa → Mu → Mu} {T : Trees (Base z X) I}
    (D : Plan T) (ccc : CCC D.Cond)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (inj : Function.Injective z)
    (missing : ∀ i ∉ B, Supplies i (tag B) z) (i : Mu) :
    test D.Cond i = Value.const D.Cond (i ∈ B) :=
  exact_value _ _ fun p => D.named_exact ccc ch inj missing p i

end Continuum.BooleanTest.Eval
end
