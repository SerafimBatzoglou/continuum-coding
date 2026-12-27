import SingularBitAgreement
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Ordinal
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ} {Q X : Type} [Preorder Q]
    {A : Book κ (Total S T Q X)} {E : Selector κ Q X} {p q : Total S T Q X}

namespace Book
variable (L : Singular.LocalGround κ) (h : Arithmetic κ) (g : Sound T)
    (sm : #Q ≤ S.width 0) (v : A.Valid S.singular T p) (al : A.internal (E.algebra S T))

include L h g sm v al

theorem againstRaw {i : Page κ} {k y z : i.N} (l : q ≤ p)
    (c : (A.cell i k y).atCond q) (r : E.raw S T i k z q) : y = z := by
  obtain ⟨n,x,rfl,b,f,a,u,e,m,t⟩ := r
  have flag : (A.side S.singular (S.page n x) b).atCond q :=
    (signs L h g sm v al _ b l).mpr f
  let D := branch v l (i := S.page n x) ⟨k,y,c⟩ flag
  let w : (rows S T n (x,b)).Node := ⟨y,k,D.level (p := q) ⟨le_rfl,c⟩⟩
  obtain ⟨u',h₁,h₂⟩ := second h g sm (i := (x,b)) D w ⟨le_rfl,c⟩ m
  have kEq : w.height = a.height := (Index.rank_inj u).symm
  have same : w = a := LevelTree.Node.same ⟨u',h₂,h₁.trans t⟩ kEq
  exact (congrArg LevelTree.Node.val same).trans (Index.rank_inj e)

theorem compare {i : Page κ} {k y z : i.N} (l : q ≤ p)
    (c : (A.cell i k y).atCond q) (d : ((E.produce S T).cell i k z).atCond q) : y = z := by
  obtain ⟨w,u,r⟩ := d _ le_rfl
  exact againstRaw L h g sm v al (u.trans l) ((A.cell i k y).down u c) r

theorem cells (i : Page κ) (k y : i.N) (l : q ≤ p) :
    (A.cell i k y).atCond q ↔ ((E.produce S T).cell i k y).atCond q := by
  have sq := sm.trans_lt (S.wideLt 0)
  constructor
  · intro c
    have a := realPage h g sq v i l ⟨k,y,c⟩
    apply ((E.produce S T).cell i k y).regular
    intro w m
    obtain ⟨t,d,z,r⟩ := E.reach g a k w
    have e := compare L h g sm v al (d.trans (m.trans l)) ((A.cell i k y).down (d.trans m) c) r
    exact ⟨t,d,e.symm ▸ r⟩
  · intro c
    have a := E.live (i := i) (p := q) ⟨k,y,c⟩
    apply (A.cell i k y).regular
    intro w m
    obtain ⟨t,d,z,r⟩ := totalCells h g sq v i (m.trans l) a k
    have e := compare L h g sm v al (d.trans (m.trans l)) r
      (((E.produce S T).cell i k y).down (d.trans m) c)
    exact ⟨t,d,e ▸ r⟩

def SameAt {P : Type} [Preorder P] (A B : Book κ P) (p : P) :=
  (∀ x, (A.bit x).atCond p ↔ (B.bit x).atCond p) ∧
  (∀ i, (A.absent i).atCond p ↔ (B.absent i).atCond p) ∧
  ∀ i k y, (A.cell i k y).atCond p ↔ (B.cell i k y).atCond p

theorem unique (l : q ≤ p) : A.SameAt (E.produce S T) q :=
  ⟨fun z => signs L h g sm v al z true l,
   fun i => (marker h g (sm.trans_lt (S.wideLt 0)) v i l).trans E.absentAt.symm,
   fun i k y => cells L h g sm v al i k y l⟩

end Book
end SingularProduct.Moving
end
