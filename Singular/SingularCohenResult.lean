import SingularRelative
/-! A single witness for every intermediate complete subalgebra of every
Cohen forcing adding at most K reals. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Factors
open Continuum SmallName Internal Value Cardinal Language Fol Ordinal
open BooleanTest (pull)
open SingularProduct SingularHeight
variable {P R : Type} [Preorder P] [Preorder R] [Nonempty P]
  {I : Type} {T : Trees}

def Throughout (π : Projection P R) (φ : PiTwo Ask Reply) :=
  (∀ f ∈ ZFC, finalTruth π f = ⊤) ∧ finalTruth π (Bound.closed φ) = ⊤ ∧
    (∀ j, finalTruth π (Powers.equality j) = ⊤) ∧
    (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K →
      let a := bSet.bv_powerset (ground P ν.ord)
      let b := ground P (ℵ_ (ω+1)).ord
      throughout π (Internal.compare a b) = ⊤ ∧ throughout π (Internal.compare b a) = ⊤)

theorem relative (π : Projection P R) {φ : PiTwo Ask Reply} (w : FullWitness φ P) :
    Throughout π φ := by
  obtain ⟨⟨_,_,_,zfc,_,_,sat,pow,eq⟩,_⟩ := w
  refine ⟨?_,(final_top π _).mpr sat,fun j => (final_top π _).mpr (eq j),?_⟩
  · intro f m
    apply (final_top ..).mpr
    exact top_unique ((le_iInf_iff.mp (le_iInf_iff.mp zfc f)) m)
  intro ν lo hi
  exact ⟨(top_iff π _).mpr (pow ν lo hi).1,(top_iff π _).mpr (pow ν lo hi).2⟩

def CohenBase (T : Trees) [Nonempty (Visible T)]
    (label : Visible T ↪ Continuum.Index (ℵ_ (ω+1)))
    (e : Coordinates I ↪ SingularProduct.Bits) (D : Set (Value (Add I)))
    (c : ContinuumChoice.Closed D) (φ : PiTwo Ask Reply) :=
  let π := toBase T e c
  Set.range (pull π) = pull (restrictBits T e) '' D ∧
  Throughout π φ ∧
  ∃ _ne : Nonempty (ContinuumChoice.Positive D),
    Presentation π label ∧
    ∀ (x : Value (Visible T)) q, (throughout π x).atCond q ↔
      ∀ s : Step π label, s.base ≤ q → ∃ p, embed π label p ≤ s ∧ x.atCond p

def UniversalWitness (T : Trees) (φ : PiTwo Ask Reply) :=
  FullWitness φ (Visible T) ∧
  ∃ (_ne : Nonempty (Visible T)) (label : Visible T ↪ Continuum.Index (ℵ_ (ω+1))),
    ∀ I : Type, #I ≤ K → ∃ e : Coordinates I ↪ SingularProduct.Bits,
      Function.Surjective (restrictBits T e).proj ∧
      ∀ (D : Set (Value (Add I))) (c : ContinuumChoice.Closed D), CohenBase T label e D c φ

theorem universal {φ : PiTwo Ask Reply} (pr : Properties T) (w : FullWitness φ (Visible T)) :
    UniversalWitness T φ := by
  let _ := pr.1
  obtain ⟨label⟩ : Nonempty (Visible T ↪ Continuum.Index (ℵ_ (ω+1))) :=
    (Cardinal.le_def _ _).mp (pr.2.1.trans_eq (mk_ord_toType _).symm)
  refine ⟨w,pr.1,label,?_⟩
  intro I s
  obtain ⟨e⟩ := number s
  refine ⟨e,ontoBits e,?_⟩
  intro D c
  let π := toBase T e c
  let _ : Nonempty (ContinuumChoice.Positive D) := Nonempty.map π.proj pr.1
  exact ⟨exactImage T e c,relative π w,inferInstance,
    presentation π label (denseBase e c) pr.2.2.1,hitStep π label⟩

theorem allBases (g : Recipe.GroundL) (p : Published) :
    ∃ T : Trees, Forest T ∧ (∀ n i, (T n i).Normal) ∧ Read.Catalogue Rows.queries T ∧
      UniversalWitness T tau := by
  obtain ⟨T,f,n,c,w⟩ := concrete g p
  exact ⟨T,f,n,c,universal (forForest (groundArithmetic g) (atLimit g) f n) w⟩

theorem cohenIntermediate :
    Consequences tau ∧ (InL → Published → ∃ T : Trees, UniversalWitness T tau) := by
  refine ⟨conclusions,fun g p => ?_⟩
  obtain ⟨T,_,_,_,w⟩ := allBases (fun x _ => g x) p
  exact ⟨T,w⟩

theorem localIntermediate (j : Inner.Jech) :
    Consequences tau ∧ (PowerL K → Published → ∃ T : Trees, UniversalWitness T tau) := by
  refine ⟨conclusions,fun g p => ?_⟩
  obtain ⟨T,_,_,_,w⟩ := allBases ((Inner.localIff j).mp g) p
  exact ⟨T,w⟩

end Singular.Factors
end
