import Continuum.BitArrays

/-! # Total decoding on all codes of a short sequence -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}


variable {T : Type}

structure FunctionAt (F : I → J → Value P) (p : P) : Prop where
  total : ∀ i, (⨆ j, F i j).atCond p
  single : ∀ q ≤ p, ∀ i j k, (F i j).atCond q → (F i k).atCond q → j = k

def ListsMaps (P I J : Type) [Preorder P] (μ : Cardinal.{0}) :=
  ∃ B : Index μ → I → J → Value P, (∀ j p, FunctionAt (B j) p) ∧
    ∀ (X : I → J → Value P) (p : P), FunctionAt X p →
      ∃ q ≤ p, ∃ j, ∀ a b, Same q (B j a b) (X a b)

/-- Partial inverse to a family of codes that are forced pairwise distinct. -/
def matchCode (C : J → T → Value P) (u : T → Value P) (j : J) :=
  ⨅ x, reads (u x) (lit (C j x))

variable {C : J → T → Value P} {u : T → Value P} {a b : J}

theorem Separated.unique (h : Separated C) (x : (matchCode C u a).atCond p)
    (y : (matchCode C u b).atCond p) : a = b := by
  simp only [matchCode,all_at,reads_iff] at x y
  exact h a b p (fun i q l => (x i q l).symm.trans (y i q l))

def readCode (C : J → T → Value P) (z : J) (u : T → Value P) (j : J) :=
  matchCode C u j ⊔ (⨆ k, matchCode C u k)ᶜ ⊓ Value.const P (j = z)

theorem Separated.read (h : Separated C) (m : (matchCode C u a).atCond p)
    (z : J) : (readCode C z u b).atCond p ↔ b = a := by
  constructor
  · intro g
    obtain ⟨q,l,d|d⟩ := g p le_rfl
    · exact h.unique d (Value.down _ l m)
    · exact (d.1 q le_rfl (pick_at a (Value.down _ l m))).elim
  · rintro rfl
    exact left_at m

theorem Separated.total (h : Separated C) (z : J) (B : I → T → Value P) (p : P) :
    FunctionAt (fun i => readCode C z (B i)) p := by
  constructor
  · intro i
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,l,d|d⟩ := (⨆ j, matchCode C (B i) j).casesAt q
    · obtain ⟨s,k,j,m⟩ := (some_at ..).mp d r le_rfl
      exact ⟨s,k.trans l,j,left_at m⟩
    · exact ⟨r,l,z,right_at ⟨d,rfl⟩⟩
  · intro q _ i a b x y
    obtain ⟨r,l,m|m⟩ := x q le_rfl
    · exact ((h.read m z).mp (Value.down _ l y)).symm
    obtain ⟨s,k,d|d⟩ := y r l
    · exact (m.1 s k (pick_at b d)).elim
    · exact Eq.trans m.2 (Eq.symm d.2)



theorem ListsBits.maps {T : Type} (list : ListsBits P I T μ)
    {C : J → T → Value P} (sep : Separated C) (z : J) : ListsMaps P I J μ := by
  obtain ⟨B,all⟩ := list
  refine ⟨fun j i => readCode C z (B j i),fun j => sep.total z _,?_⟩
  intro F p fn
  let A (i : I) (t : T) := ⨆ b, F i b ⊓ C b t
  obtain ⟨q,l,j,e⟩ := all A p
  have yes (i : I) (b : J) (r : P) (k : r ≤ q) (m : (F i b).atCond r) :
      (matchCode C (B j i) b).atCond r := by
    simp only [matchCode,all_at,reads_iff]
    intro t s d
    rw [e i t s (d.trans k)]
    constructor
    · intro g
      apply Value.regular
      intro v u
      obtain ⟨w,c,a,x,y⟩ := (some_at ..).mp g v u
      have wr := c.trans (u.trans d)
      obtain rfl := fn.single w (wr.trans (k.trans l)) i a b x (Value.down _ wr m)
      exact ⟨w,c,y⟩
    · exact fun g => pick_at b ⟨Value.down _ d m,g⟩
  refine ⟨q,l,j,fun i b r k => ⟨?_,fun m => left_at (yes i b r k m)⟩⟩
  intro m
  apply Value.regular
  intro s d
  obtain ⟨t,u,a,x⟩ := (some_at ..).mp (fn.total i) s (d.trans (k.trans l))
  have eq : b = a := (sep.read (yes i a t (u.trans (d.trans k)) x) z).mp
    (Value.down _ (u.trans d) m)
  exact ⟨t,u,eq.symm ▸ x⟩

end Continuum.Preparation.Batch
end
