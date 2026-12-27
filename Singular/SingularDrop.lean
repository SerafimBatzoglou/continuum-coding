import SingularProductionValid
/-! Local invariance of the actual complete Boolean hull under deleting
all opposite-side coordinates at one bit. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal LevelTree Set ContinuumChoice
variable {κ θ ρ : Cardinal.{0}} {I : Type} {F : I → LevelTree ρ} {B : Set I}
    {S : Scale κ} {T : Table κ} {Q X P : Type} [Preorder Q] [Preorder P]

def erase (C : Set I) (p : Product θ F B) : Product θ F (B ∩ C) :=
  ⟨p.supp ∩ C,fun _ h => ⟨p.sub h.1,h.2⟩,
    (mk_le_mk_of_subset inter_subset_left).trans_lt p.small,p.val⟩

theorem eraseLift (inf : ℵ₀ ≤ θ) (C : Set I) (p : Product θ F B)
    (r : Product θ F (B ∩ C)) (l : r ≤ erase C p) : ∃ q ≤ p, erase C q ≤ r := by
  classical
  have sz := (mk_union_le p.supp r.supp).trans_lt (add_lt_of_lt inf p.small r.small)
  let q : Product θ F B := ⟨_,union_subset p.sub (r.sub.trans inter_subset_left),sz,
    fun i => if i ∈ C then r.val i else p.val i⟩
  refine ⟨q,⟨subset_union_left,?_⟩,⟨fun _ hi => ⟨Or.inr hi,(r.sub hi).2⟩,?_⟩⟩
  · intro i hi
    by_cases k : i ∈ C
    · simpa [q,k,erase] using l.2 i ⟨hi,k⟩
    · simp [q,k]
  · intro i hi
    simp [q,erase,(r.sub hi).2]

def keep (S : Scale κ) (z : Index κ) (d : Bool) (n : ℕ) : Set (Tag (S.prev n)) :=
  {i | (S.page n i.1).key S.singular = z → i.2 = d}

def remain (S : Scale κ) (z : Index κ) (d : Bool) (n : ℕ) :=
  selected S n ∩ keep S z d n

def drop (S : Scale κ) (T : Table κ) (Q X : Type) [Preorder Q] (z : Index κ) (d : Bool) :
    Projection (Total S T Q X) (Outer S (rows S T) (remain S z d) Q X) where
  proj p := (fun n => erase (keep S z d n) (p.1 n),p.2)
  mono := by
    intro p q l
    refine ⟨fun n => ⟨?_,?_⟩,l.2⟩
    · exact fun _ h => ⟨(l.1 n).1 h.1,h.2⟩
    · exact fun _ h => (l.1 n).2 _ h.1
  lift := by
    intro p s l
    choose q h k using fun n => eraseLift (S.wide n).le (keep S z d n) (p.1 n) (s.1 n) (l.1 n)
    exact ⟨(q,s.2),⟨h,l.2⟩,k,le_rfl⟩

namespace Book
def fields (A : Book κ P) : Set (Value P) :=
  range A.bit ∪ range A.absent ∪ {v | ∃ i k y, A.cell i k y = v}
def internal (A : Book κ P) (D : Set (Value P)) := A.fields ⊆ D
theorem atCell {A : Book κ P} {D : Set (Value P)} (e : A.internal D)
    (i : Page κ) (k y : i.N) : A.cell i k y ∈ D :=
  e (Or.inr ⟨i,k,y,rfl⟩)
end Book

namespace Selector
variable (E : Selector κ Q X)
def algebra (S : Scale κ) (T : Table κ) := hull (E.produce S T).fields

theorem respects {z : Index κ} {d : Bool} {p : Total S T Q X}
    (flag : (signed (E z) d).atCond p.2) {v : Value (Total S T Q X)}
    (m : v ∈ E.algebra S T) :
    Respects (drop S T Q X z d) (· ≤ p) v.atCond := by
  let π := drop S T Q X z d
  let D : Set (Value (Total S T Q X)) := {u | Respects π (· ≤ p) u.atCond}
  have down : ∀ r t, t ≤ r → r ≤ p → t ≤ p := fun _ _ l a => l.trans a
  have c : ContinuumChoice.Closed D :=
    ⟨fun a => negRespects π _ down a,fun h => joinRespects π _ down (fun _ k => h k)⟩
  apply hull_le c _ m
  rintro v ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,k,y,rfl⟩)
  · exact fun _ _ _ _ l b => (E i).down l.2 b
  · exact fun _ _ _ _ _ b => E.absentAt.mpr (E.absentAt.mp b)
  change Respects π (· ≤ p) (Value.close _).atCond
  apply closeRespects π _ down
  rintro r t u _ l ⟨n,x,rfl,b,f,a,j,w,o,g⟩
  have ok : (x,b) ∈ keep S z d n := by
    intro e
    change (S.page n x).key S.singular = z at e
    change (signed (E _) b).atCond r.2 at f
    rw [e] at f
    exact sameSign f ((signed (E z) d).down u.2 flag)
  exact ⟨n,x,rfl,b,(E.flag _ _ _).down l.2 f,a,j,w,
    ((l.1 n).1 ⟨o,ok⟩).1,((l.1 n).2 _ ⟨o,ok⟩).trans g⟩

end Selector
end SingularProduct.Moving
end
