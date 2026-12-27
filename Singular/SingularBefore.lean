import SingularListing
import SingularBuilder
noncomputable section
namespace Singular.Ranks
open Continuum Cardinal Ordinal Godel Syntax

structure Q where
  a : Z
  b : Z
  x : Z
  y : Z

def Below (q : Q) (δ : Z) := q.a ∈ δ ∧ q.b ∈ δ ∧ q.x ∈ δ ∧ q.y ∈ δ
def Less (q r : Q) := Below q r.a ∨ Below q r.b ∨ Below q r.x ∨ Below q r.y
def Lex (q r : Q) := q.a ∈ r.a ∨ q.a = r.a ∧
  (q.b ∈ r.b ∨ q.b = r.b ∧ (q.x ∈ r.x ∨ q.x = r.x ∧ q.y ∈ r.y))
def Earlier (q r : Q) := Less q r ∨ ¬Less r q ∧ Lex q r
def Line (G : Q) (i : Z) (q : Q) :=
  pr i q.a ∈ G.a ∧ pr i q.b ∈ G.b ∧ pr i q.x ∈ G.x ∧ pr i q.y ∈ G.y
def All (δ : Z) (P : Q → Prop) := ∀ q, Below q δ → P q
def SomeQ (δ : Z) (P : Q → Prop) := ∃ q, Below q δ ∧ P q

variable {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ)
def put (q : Four μ) : Q := ⟨pt q.1,pt q.2.1,pt q.2.2.1,pt q.2.2.2⟩

theorem put_inj : Function.Injective (put (μ := μ)) := by
  rintro ⟨a,b,x,y⟩ ⟨c,d,u,v⟩ e
  simpa only [put,Q.mk.injEq,pt_inj.eq_iff,Prod.mk.injEq] using e

theorem below_pt (q : Four μ) (i : I μ) :
    Below (put q) (pt i) ↔ (quad inf).peak q < i := by
  simp only [Below,put,pt_lt,quad,Packing.Block.pair,Packing.coord,id_eq,max_lt_iff]

theorem less_pt (q r : Four μ) :
    Less (put q) (put r) ↔ (quad inf).peak q < (quad inf).peak r := by
  rw [Less]
  change (Below (put q) (pt r.1) ∨ Below (put q) (pt r.2.1) ∨
    Below (put q) (pt r.2.2.1) ∨ Below (put q) (pt r.2.2.2)) ↔ _
  simp only [below_pt inf]
  change _ ↔ _ < max r.1 (max r.2.1 (max r.2.2.1 r.2.2.2))
  simp only [lt_max_iff]

theorem lex_pt (q r : Four μ) :
    Lex (put q) (put r) ↔ (quad inf).lex q r := by
  simp only [Lex,put,pt_lt,pt_inj.eq_iff,quad,Packing.Block.pair,Packing.coord,Prod.lex_def]

theorem earlier_pt (q r : Four μ) :
    Earlier (put q) (put r) ↔ (quad inf).rank q < (quad inf).rank r := by
  rw [strict,Earlier,less_pt inf,less_pt inf,lex_pt inf,Packing.Block.earlier_iff]
  constructor
  · rintro (h|⟨l,m⟩)
    · exact Or.inl h
    rcases (not_lt.mp l).eq_or_lt with e|h
    · exact Or.inr ⟨e,m⟩
    · exact Or.inl h
  · exact fun h => h.imp_right fun t => ⟨not_lt.mpr t.1.le,t.2⟩

variable {W : Type 1} {α : Type} {v : Env W α} {q r : W → Q} {d : W → Z}

def Arguments (v : Env W α) (q : W → Q) :=
  Term v (fun w => (q w).a) ∧ Term v (fun w => (q w).b) ∧
  Term v (fun w => (q w).x) ∧ Term v (fun w => (q w).y)

theorem synBelow (t : Arguments v q) (s : Term v d) :
    Built v (fun w => Below (q w) (d w)) := by
  obtain ⟨a,b,x,y⟩ := t
  unfold Below
  buildMatrix

theorem synLess (t : Arguments v q) (s : Arguments v r) :
    Built v (fun w => Less (q w) (r w)) := by
  obtain ⟨a,b,x,y⟩ := s
  exact either (synBelow t a) (either (synBelow t b) (either (synBelow t x) (synBelow t y)))

theorem synLex (t : Arguments v q) (s : Arguments v r) :
    Built v (fun w => Lex (q w) (r w)) := by
  obtain ⟨a,b,x,y⟩ := t
  obtain ⟨c,d,u,z⟩ := s
  unfold Lex
  buildMatrix

theorem synEarlier (t : Arguments v q) (s : Arguments v r) :
    Built v (fun w => Earlier (q w) (r w)) :=
  either (synLess t s) (both (no (synLess s t)) (synLex t s))

theorem synLine (t : Arguments v q) (b : Term v d) (s : Arguments v r) :
    Built v (fun w => Line (q w) (d w) (r w)) := by
  obtain ⟨a,j,x,y⟩ := t
  obtain ⟨c,k,u,z⟩ := s
  unfold Line
  buildMatrix

end Singular.Ranks
end
