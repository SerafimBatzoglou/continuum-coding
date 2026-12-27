import SingularWideQuiz
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks
open SingularProduct.Moving (Page mark mark_lt mark_inj history place Prefix Agree)
variable {κ : Cardinal.{0}} {M t x r : Z}

def Prior (M t x w y : Z) :=
  ∃ H ∈ M, ∃ D ∈ M, ∃ p ∈ M, ∃ q ∈ M,
    Decode M t x H p ∧ Decode M w y D q ∧ (t = w ∨ (t ∈ w ∧ t ∈ D)) ∧
      ∀ z ∈ t, (z ∈ H → z ∈ D) ∧ (z ∈ D → z ∈ H)

def Switch (M t x z : Z) := ∃ H ∈ M, ∃ p ∈ M, Decode M t x H p ∧ Rows.Flag M z p

def Check (b : Bool) (M t r x k y j w : Z) :=
  ∃ L ∈ M, ∃ P ∈ M, Selected M t r L P ∧
    ∃ v ∈ M, v = Num b.toNat ∧ ∃ i ∈ M, i = pr x v ∧
      tr i k y ∈ L ∧ (k = j → y = w) ∧ (k ∈ j → tr i y w ∈ P)

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e f g h : W → Z}
theorem synPrior (i : Term v a) (j : Term v b) (k : Term v c) (r : Term v d) (x : Term v e) :
    Built v (fun w => Prior (a w) (b w) (c w) (d w) (e w)) := by
  unfold Prior
  repeat' first | apply synDecode | matrixStep

theorem synSwitch (i : Term v a) (j : Term v b) (k : Term v c) (r : Term v d) :
    Built v (fun w => Switch (a w) (b w) (c w) (d w)) := by
  unfold Switch
  repeat' first | apply synDecode | apply Rows.synFlag | matrixStep

set_option maxHeartbeats 1200000 in
theorem synCheck (side : Bool) (i : Term v a) (j : Term v b) (k : Term v c) (r : Term v d)
    (x : Term v e) (y : Term v f) (s : Term v g) (t : Term v h) :
    Built v (fun w => Check side (a w) (b w) (c w) (d w) (e w) (f w) (g w) (h w)) := by
  unfold Check
  repeat' first | apply synSelected | apply synNum | rowStep

namespace Zone
variable (u : Zone κ) (l : Local κ M) (L : Singular.LocalGround κ) {z : Z}
include u l L
theorem prior (i j : Page κ) :
    Prior M (mark i.a) (pt i.x) (mark j.a) (pt j.x) ↔ i.first j := by
  unfold Prior
  simp only [pageDecode l L u.singular]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,a,b⟩
    exact ⟨a.imp (fun k => mark_inj k) id,fun x m => ⟨(b x m).1,(b x m).2⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨_,pastMem l u.singular i,_,pastMem l u.singular j,_,l.point _,_,l.point _,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,a.imp (congrArg mark) id,fun x m => ⟨(b x m).mp,(b x m).mpr⟩⟩

theorem switch (m : z ∈ κ.ord.toZFSet) (i : Page κ) :
    Switch M (mark i.a) (pt i.x) z ↔ z = u.address (.flag (i.key u.singular)) := by
  constructor
  · rintro ⟨_,_,_,_,d,t⟩
    obtain ⟨rfl,rfl⟩ := (pageDecode l L u.singular i).mp d
    exact (u.flag l m _).mp t
  · intro h
    exact ⟨_,pastMem l u.singular i,_,l.point _,(pageDecode l L u.singular i).mpr ⟨rfl,rfl⟩,
      (u.flag l m _).mpr h⟩
omit l L

theorem check {T : SingularProduct.Moving.Table κ} (m : Local κ (site κ))
    (g : Chosen u.singular T) (b : Bool) (i : Page κ) (k y j w : i.N) :
    Check b (site κ) (mark i.a) (sizeOfPage i) (pt i.x) (pt k) (pt y) (pt j) (pt w) ↔
      SingularProduct.Moving.Fits (i.tree T b) k y j w := by
  obtain ⟨A,a,B,d,h,t⟩ := g i.a i.inf i.lt
  let n := row u.singular i.a i.inf i.lt
  let p : Labels n := (i.x,b)
  have eq : (tr (label p) (pt k) (pt y) ∈ A ∧ (pt k = pt j → pt y = pt w) ∧
      (pt k ∈ pt j → tr (label p) (pt y) (pt w) ∈ B)) ↔
      SingularProduct.Moving.Fits (i.tree T b) k y j w := by
    have lev : tr (label p) (pt k) (pt y) ∈ A ↔ y ∈ (i.tree T b).level k := (t p).level k y
    have edge : tr (label p) (pt y) (pt w) ∈ B ↔ (i.tree T b).pred y w := (t p).pred y w
    simp only [SingularProduct.Moving.Fits,lev,edge,pt_inj.eq_iff,pt_lt]
  constructor
  · rintro ⟨_,c,_,f,o,_,_,rfl,_,_,rfl,q⟩
    obtain ⟨rfl,rfl⟩ := selectedUnique m a d c f h o
    exact eq.mp q
  · intro q
    exact ⟨_,a,_,d,h,_,numMem m b.toNat,rfl,_,incl m (labelSmall p),rfl,eq.mpr q⟩

end Zone

end Singular.Wide
end
