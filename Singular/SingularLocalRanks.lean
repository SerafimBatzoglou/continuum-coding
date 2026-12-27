import SingularLocal
noncomputable section
namespace Singular.Ranks
open Continuum Language Godel Syntax Cardinal Ordinal

def HasProgram (W i : Z) :=
  ∃ δ ∈ W, i ∈ δ ∧ ∃ e ∈ W, ∃ H ∈ W, ∃ F ∈ W, SomeQ W (Program δ e H F)
def Gives (M i z : Z) :=
  ∃ W ∈ M, ∃ δ ∈ W, i ∈ δ ∧ ∃ e ∈ W, ∃ H ∈ W, ∃ F ∈ W,
    SomeQ W fun G => Program δ e H F G ∧ z ∈ H ∧ pr i z ∈ F
def RanksTo (M i : Z) (q : Q) :=
  ∃ W ∈ M, ∃ δ ∈ W, i ∈ δ ∧ ∃ e ∈ W, ∃ H ∈ W, ∃ F ∈ W,
    SomeQ W fun G => Program δ e H F G ∧ Below q δ ∧ Line G i q

variable {W : Type 1} {α : Type} {v : Env W α} {d a b : W → Z} {q : W → Q}
set_option maxHeartbeats 1200000

theorem synHas (h : Term v d) (i : Term v a) :
    Built v (fun w => HasProgram (d w) (a w)) := by
  unfold HasProgram
  repeat' first | apply synProgram | quadStep

theorem synGives (h : Term v d) (i : Term v a) (z : Term v b) :
    Built v (fun w => Gives (d w) (a w) (b w)) := by
  unfold Gives
  repeat' first | apply synProgram | quadStep

theorem synRanksTo (h : Term v d) (i : Term v a) (u : Arguments v q) :
    Built v (fun w => RanksTo (d w) (a w) (q w)) := by
  obtain ⟨a₁,b₁,x₁,y₁⟩ := u
  unfold RanksTo
  repeat' first | apply synProgram | quadStep

variable {μ : Cardinal.{0}} {M : Z} (l : Local μ M)
include l

theorem hasTable (i : I μ) : ∃ W ∈ M, HasProgram W (pt i) := by
  let u := fun _ : Unit => pt i
  have sy : Built (base (Unit ⊕ Unit)) (fun w => HasProgram (w (.inr ())) (w (.inl ()))) :=
    synHas (Syntax.first _) (Syntax.first _)
  let δ := insert (pt i) (pt i)
  have o : δ.IsOrdinal := ZFSet.isOrdinal_succ (ZFSet.isOrdinal_toZFSet _)
  have m : pt i ∈ δ := by simp [δ]
  have s : δ ∈ μ.ord.toZFSet := by
    have e : δ = (Order.succ (Continuum.Index.rank i)).toZFSet := by
      rw [Order.succ_eq_add_one,toZFSet_add_one]
      rfl
    rw [e,toZFSet_mem_toZFSet_iff]
    exact (isSuccLimit_ord l.big.le).succ_lt (Continuum.Index.rank_lt i)
  obtain ⟨H,F,G,p⟩ := programExists l.big.le o s
  let t : Z := {δ,∅,H,F,G.a,G.b,G.x,G.y}
  apply l.shrink u (fun _ => l.point i) sy t
  refine ⟨δ,?_,m,∅,?_,H,?_,F,?_,G,?_,p⟩ <;> simp [t,Below]

theorem gives (i : I μ) (z : Z) : Gives M (pt i) z ↔ z = listing l.big.le i := by
  constructor
  · rintro ⟨W,h,δ,k,m,e,_,H,_,F,_,G,_,p,j,c⟩
    exact programExact _ ((l.ord p.1).mp (l.down h k)) p i m z j c
  · rintro rfl
    obtain ⟨W,h,δ,k,m,e,o,H,n,F,g,G,r,p⟩ := hasTable l i
    exact ⟨W,h,δ,k,m,e,o,H,n,F,g,G,r,p,programOnto _ ((l.ord p.1).mp (l.down h k)) p i m⟩

theorem ranksTo (i : I μ) (q : Four μ) :
    RanksTo M (pt i) (put q) ↔ (quad l.big.le).rank q = i := by
  constructor
  · rintro ⟨W,h,δ,k,m,e,_,H,_,F,_,G,_,p,b,c⟩
    exact pt_inj (rankExact _ p.1 ((l.ord p.1).mp (l.down h k)) p.2.2.2.1 _ m q b c)
  · rintro rfl
    obtain ⟨W,h,δ,k,m,e,o,H,n,F,g,G,r,p⟩ := hasTable l ((quad l.big.le).rank q)
    have d := indexMember l.big.le p.1 m
    exact ⟨W,h,δ,k,m,e,o,H,n,F,g,G,r,p,d,(rankLine _ p.1
      ((l.ord p.1).mp (l.down h k)) p.2.2.2.1 _ m q d).mpr rfl⟩

end Singular.Ranks
end
