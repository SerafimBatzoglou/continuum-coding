import SingularOrderEnumeration
/-! Exact proper initial segments, tested in the entire universe. A certificate
includes the next *new* item, which rules out both repeated endpoints and the whole order. -/
noncomputable section
namespace Singular.Orders
open Continuum Language Godel Ranks Syntax Cardinal Ordinal

def Witness (b : Bool) (k i z B : Z) := ∃ W ∈ B, Output b k i z W
def Cut (b : Bool) (k S B : Z) :=
  ∃ i ∈ B, ∃ y ∈ B, (¬ y ∈ S) ∧ Witness b k i y B ∧
  (∀ t ∈ i, ∃ z ∈ S, Witness b k t z B) ∧ (∀ z ∈ S, ∃ t ∈ i, Witness b k t z B)

variable {W : Type 1} {α : Type} {v : Env W α} {a c d e : W → Z}

theorem synWit (b : Bool) (k : Term v a) (i : Term v c) (z : Term v d) (u : Term v e) :
    Built v (fun w => Witness b (a w) (c w) (d w) (e w)) := by
  unfold Witness
  repeat' first | apply synOut | matrixStep

theorem synCut (b : Bool) (k : Term v a) (z : Term v c) (u : Term v d) :
    Built v (fun w => Cut b (a w) (c w) (d w)) := by
  unfold Cut
  repeat' first | apply synWit | matrixStep

theorem cutSyntax (b : Bool) :
    ∃ p : Matrix (Option Bool), ∀ w, p.eval belongs w ↔
      Cut b (w (some false)) (w (some true)) (w none) :=
  liftToMatrix (synCut b (Syntax.first _) (Syntax.first _) (Syntax.first _))

def segments (b : Bool) : Existential Bool := ⟨(cutSyntax b).choose⟩

theorem seg_iff (b : Bool) (k S : Z) :
    (segments b).inV (duoArgs k S) ↔ ∃ B, Cut b k S B :=
  exists_congr fun _ => (cutSyntax b).choose_spec _

variable {A : V} {b : Bool} {i z S B : Z}

theorem wit (h : Canonical A) (w : Witness b top.val i z B) :
    ∃ j : Pos, pt j = i ∧ name b ((book h b).atPos j) = z := by
  obtain ⟨W,_,u⟩ := w
  exact (out_iff h _ _ _).mp ⟨_,u⟩

theorem below {j : Pos} (m : i ∈ pt j) : ∃ t : Pos, t < j ∧ pt t = i := by
  obtain ⟨t,rfl⟩ := pt_onto ((ZFSet.isOrdinal_toZFSet _).isTransitive _ (pt_in j) m)
  exact ⟨t,pt_lt.mp m,rfl⟩

def Initial (h : Canonical A) (b : Bool) (y : D b) (S : Z) :=
  ∀ z : Z, z ∈ S ↔ ∃ x, (book h b).before x y ∧ name b x = z

theorem exactCut (h : Canonical A) (q : Cut b top.val S B) :
    ∃ y, Initial h b y S := by
  let L := book h b
  obtain ⟨i,_,y,_,fresh,w,all,only⟩ := q
  obtain ⟨j,rfl,rfl⟩ := wit h w
  have hit (t : Pos) (e : t < j) : name b (L.atPos t) ∈ S := by
    obtain ⟨z,m,v⟩ := all (pt t) (pt_lt.mpr e)
    obtain ⟨u,eq,rfl⟩ := wit h v
    obtain rfl := pt_inj eq
    exact m
  have first_eq : L.first (L.atPos j) = j := by
    apply le_antisymm (L.earliest _)
    apply le_of_not_gt
    intro lt
    have m := hit _ lt
    rw [L.hit] at m
    exact fresh m
  refine ⟨L.atPos j,fun z => ?_⟩
  constructor
  · intro m
    obtain ⟨i,e,v⟩ := only z m
    obtain ⟨t,lt,rfl⟩ := below e
    obtain ⟨u,eq,rfl⟩ := wit h v
    obtain rfl := pt_inj eq
    exact ⟨_,(L.earliest _).trans_lt (lt.trans_eq first_eq.symm),rfl⟩
  · rintro ⟨x,lt,rfl⟩
    have m := hit (L.first x) (LT.lt.trans_eq lt first_eq)
    rwa [L.hit] at m

theorem buildCut (h : Canonical A) (y : D b) (s : Initial h b y S) :
    ∃ B, Cut b top.val S B := by
  let L := book h b
  have cert (j : Pos) : ∃ W, Output b top.val (pt j) (name b (L.atPos j)) W :=
    (out_iff h _ _ _).mpr ⟨j,rfl,rfl⟩
  choose f hf using cert
  let B := insert (pt (L.first y)) (insert (name b y) (ZFSet.range f))
  have w (j : Pos) : Witness b top.val (pt j) (name b (L.atPos j)) B :=
    ⟨f j,by simp only [B,ZFSet.mem_insert_iff]; exact .inr (.inr (ZFSet.mem_range.mpr ⟨j,rfl⟩)),hf j⟩
  refine ⟨B,pt (L.first y),by simp [B],name b y,by simp [B],?_,?_,?_,?_⟩
  · intro m
    obtain ⟨x,g,eq⟩ := (s _).mp m
    obtain rfl := name_inj b eq
    exact lt_irrefl _ g
  · have v := w (L.first y)
    rwa [L.hit] at v
  · intro i m
    obtain ⟨t,lt,rfl⟩ := below m
    exact ⟨_,(s _).mpr ⟨_,(L.earliest _).trans_lt lt,rfl⟩,w t⟩
  · intro z m
    obtain ⟨x,g,rfl⟩ := (s _).mp m
    have v := w (L.first x)
    rw [L.hit] at v
    exact ⟨_,pt_lt.mpr g,v⟩

theorem good (h : Canonical A) (b : Bool) (S : Z) :
    (segments b).inV (duoArgs top.val S) ↔ ∃ y, Initial h b y S := by
  rw [seg_iff]
  exact ⟨fun ⟨_,u⟩ => exactCut h u,fun ⟨y,s⟩ => buildCut h y s⟩

end Singular.Orders
end
