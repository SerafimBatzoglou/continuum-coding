import SingularQueries
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read

abbrev Inspection := Bool → Z → Z → Z → Z → Z → Z → Prop
def Expressed (B : Inspection) :=
  ∀ b, ∀ {W : Type 1} {α : Type} {v : Env W α} {m p k y r u : W → Z},
    Term v m → Term v p → Term v k → Term v y → Term v r → Term v u →
      Built v (fun w => B b (m w) (p w) (k w) (y w) (r w) (u w))

def Conflict (B : Inspection) (b : Bool) (M x y z : Z) :=
  ∃ p ∈ M, ∃ k ∈ M, ∃ v ∈ M, ∃ r ∈ M, ∃ u ∈ M,
    Flag M x p ∧ Cell M y p k v ∧ Cell M z p r u ∧ ¬B b M p k v r u
def Reads (B : Inspection) (M : Z) (T : Trees) :=
  ∀ b n (i : Places n) (k y r u : N n), B b M (pt i.val) (pt k) (pt y) (pt r) (pt u) ↔
    Fits (T n (i,b)) k y r u

variable {M x y z : Z} {T : Trees} {B : Inspection}

set_option maxHeartbeats 800000 in
theorem synConflict (e : Expressed B) (b : Bool) :
    Built (base Slot) (fun w => Conflict B b (w .k) (w .b) (w .x) (w .w)) := by
  unfold Conflict
  repeat' first | apply e | apply synCell | apply synFlag | matrixStep

theorem conflict_iff (l : Local K M) (f : Reads B M T) (b : Bool)
    (h : x ∈ top.val) (g : y ∈ top.val) (t : z ∈ top.val) :
    Conflict B b M x y z ↔ Reject T b x y z := by
  constructor
  · rintro ⟨p,m,k,_,v,_,r,_,u,_,a,c,d,w⟩
    obtain ⟨n,i,k',v',rfl,rfl,rfl,c'⟩ := (cell_iff l g).mp c
    obtain ⟨j,eq,a'⟩ := (flag_iff l h m).mp a
    obtain rfl := pt_inj eq
    obtain ⟨o,i',r',u',e,rfl,rfl,d'⟩ := (cell_iff l t).mp d
    obtain rfl := samePlace (i := i) (j := i') e
    obtain rfl : i = i' := Subtype.ext (pt_inj e)
    exact ⟨n,i,k',v',r',u',a'.symm,c'.symm,d'.symm,mt (f b n i k' v' r' u').mpr w⟩
  · rintro ⟨n,i,k,v,r,u,a,c,d,w⟩
    exact ⟨_,l.point i.val,_,localHt l k,_,localHt l v,_,localHt l r,_,localHt l u,
      (flag_iff l h (l.point i.val)).mpr ⟨i.val,rfl,a.symm⟩,
      (cell_iff l g).mpr ⟨n,i,k,v,rfl,rfl,rfl,c.symm⟩,
      (cell_iff l t).mpr ⟨n,i,r,u,rfl,rfl,rfl,d.symm⟩,mt (f b n i k v r u).mp w⟩

def tests (e : Expressed B) : Queries :=
  ⟨good,need,answer,fun b => query (P := Conflict B b) (synConflict e b)⟩

theorem catalogue (e : Expressed B) (l : Local K (site K)) (f : Reads B (site K) T) :
    Catalogue (tests e) T := by
  constructor
  · intro x h
    exact (queryEval (P := fun m x _ _ => Allow m x) goodSyntax _ _ _ _).trans (allow_iff l h)
  · intro x h
    exact (queryEval (P := fun m x _ _ => Must m x) needSyntax _ _ _ _).trans (must_iff l h)
  · intro x h y k
    exact (queryEval (P := fun m x y _ => Same m x y) answerSyntax _ _ _ _).trans
      (same_iff l h k)
  · intro b x h y k z j
    exact (queryEval (P := Conflict B b) (synConflict e b) _ _ _ _).trans
      (conflict_iff l f b h k j)

end Singular.Rows
end
