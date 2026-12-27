import SingularWideResult
noncomputable section
namespace SingularProduct.Moving.Selector
open Continuum Cardinal Set LevelTree ContinuumChoice Value
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ} {Q X : Type} [Preorder Q]
    {E : Selector κ Q X} {p q : Total S T Q X}

def allowed (E : Selector κ Q X) (S : Scale κ) (u : Q × Cohen X Bool)
    (n : ℕ) : Set (Tag (S.prev n)) :=
  {i | ∃ v ≤ u, (E.flag (S.page n i.1) S.singular i.2).atCond v}

def restrict (E : Selector κ Q X) (S : Scale κ) (T : Table κ) (u : Q × Cohen X Bool) :
    Projection (Total S T Q X)
      (Outer S (rows S T) (fun n => selected S n ∩ E.allowed S u n) Q X) where
  proj p := (fun n => erase (E.allowed S u n) (p.1 n),p.2)
  mono := by
    intro p q l
    refine ⟨fun n => ⟨?_,?_⟩,l.2⟩
    · exact fun _ h => ⟨(l.1 n).1 h.1,h.2⟩
    · exact fun _ h => (l.1 n).2 _ h.1
  lift := by
    intro p s l
    choose q h k using fun n => eraseLift (S.wide n).le (E.allowed S u n) (p.1 n) (s.1 n) (l.1 n)
    exact ⟨(q,s.2),⟨h,l.2⟩,k,le_rfl⟩

theorem restricts (u : Q × Cohen X Bool) {v : Value (Total S T Q X)}
    (m : v ∈ E.algebra S T) :
    Respects (E.restrict S T u) (fun r => r.2 ≤ u) v.atCond := by
  let π := E.restrict S T u
  let D : Set (Value (Total S T Q X)) := {a | Respects π (fun r => r.2 ≤ u) a.atCond}
  have down : ∀ r t : Total S T Q X, t ≤ r → r.2 ≤ u → t.2 ≤ u := fun _ _ l a => l.2.trans a
  have c : ContinuumChoice.Closed D :=
    ⟨fun a => negRespects π _ down a,fun h => joinRespects π _ down (fun _ k => h k)⟩
  apply hull_le c _ m
  rintro v ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,k,y,rfl⟩)
  · exact fun _ _ _ _ l b => (E i).down l.2 b
  · exact fun _ _ _ _ _ b => E.absentAt.mpr (E.absentAt.mp b)
  change Respects π _ (Value.close _).atCond
  apply closeRespects π _ down
  rintro r t d _ l ⟨n,x,rfl,b,f,a,j,w,o,g⟩
  have ok : (x,b) ∈ E.allowed S u n := ⟨_,d,f⟩
  exact ⟨n,x,rfl,b,(E.flag _ _ _).down l.2 f,a,j,w,
    ((l.1 n).1 ⟨o,ok⟩).1,((l.1 n).2 _ ⟨o,ok⟩).trans g⟩

def trim (E : Selector κ Q X) (q : Total S T Q X) (u : Q × Cohen X Bool) :
    Total S T Q X :=
  (fun n => ⟨_,inter_subset_left.trans (q.1 n).sub,
    (mk_le_mk_of_subset (show (q.1 n).supp ∩ E.allowed S u n ⊆ (q.1 n).supp from
      inter_subset_left)).trans_lt (q.1 n).small,(q.1 n).val⟩,u)

theorem trimmed (l : p.2 ≤ q.2) {x : Value (Total S T Q X)}
    (g : x ∈ E.algebra S T) (a : x.atCond q) : x.atCond (E.trim q p.2) := by
  have f : (q.1,p.2) ≤ q := ⟨le_rfl,l⟩
  apply restricts p.2 g (q.1,p.2) (E.trim q p.2) le_rfl le_rfl _ (x.down f a)
  refine ⟨fun n => ⟨?_,?_⟩,le_rfl⟩
  · exact fun _ k => ⟨k,k.2⟩
  · exact fun _ _ => le_rfl

end SingularProduct.Moving.Selector
end
