import SingularSelection
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read

def Consult : Inspection := fun b M p k y r u =>
  ∃ t ∈ M, ∃ s ∈ M, Place M t p ∧ Advance M t s ∧
    ∃ L ∈ M, ∃ P ∈ M, Selected M t s L P ∧
      ∃ v ∈ M, v = Num b.toNat ∧ ∃ i ∈ M, i = pr p v ∧
        tr i k y ∈ L ∧ (k = r → y = u) ∧ (k ∈ r → tr i y u ∈ P)

set_option maxHeartbeats 1600000 in
theorem expressed : Expressed Consult := by
  intro b W α v m p k y r u a c d e f g
  unfold Consult
  repeat' first
    | apply synPlace | apply synAdvance | apply synSelected | apply synNum | rowStep

theorem reads {T : Trees} (l : Local K (site K)) (g : ∀ n, Canonical (T n)) :
    Reads Consult (site K) T := by
  intro b n i k y r u
  obtain ⟨L,a,P,d,h,m⟩ := g n
  have p : Place (site K) (widthSet n) (pt i.val) := (place_iff l i.val).mpr (rowpoint i).symm
  have unique {x : Z} (q : Place (site K) x (pt i.val)) : x = widthSet n :=
    ((place_iff l i.val).mp q).trans (rowpoint i)
  have eq : (tr (label (i,b)) (pt k) (pt y) ∈ L ∧ (pt k = pt r → pt y = pt u) ∧
      (pt k ∈ pt r → tr (label (i,b)) (pt y) (pt u) ∈ P)) ↔
      Fits (T n (i,b)) k y r u := by
    simp only [Fits,(m _).level,(m _).pred,pt_inj.eq_iff,pt_lt]
  constructor
  · rintro ⟨t,_,s,w,v,z,A,c,B,f,o,_,_,rfl,_,_,rfl,q⟩
    obtain rfl := unique v
    obtain rfl := (advance l (2*n+1) w).mp z
    obtain ⟨rfl,rfl⟩ := selectedUnique l a d c f h o
    exact eq.mp q
  · intro q
    exact ⟨_,localCard l (2*n+1),_,localCard l (2*n+2),p,(advance l _ (localCard l _)).mpr rfl,
      _,a,_,d,h,_,localNum l b.toNat,rfl,_,incl l (labelSmall (i,b)),rfl,eq.mpr q⟩

def queries : Queries := tests expressed

theorem constructed (l : Recipe.GroundL) (h : Arithmetic) (s : FreeInput) :
    ∃ T : Trees, Forest T ∧ (∀ n i, (T n i).Normal) ∧ Catalogue queries T := by
  obtain ⟨T,g,o,k⟩ := chosenForest (siteLocal l) h s
  exact ⟨T,g,o,catalogue expressed (siteLocal l) (reads (siteLocal l) k)⟩

end Singular.Rows
end
