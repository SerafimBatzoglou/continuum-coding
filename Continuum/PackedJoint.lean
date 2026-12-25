import Continuum.NamedPacking

/-! # Amalgamating legal finite conditions below a common pack -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}
open Iteration (Label Point NumberedName TreeInput firstLevel height BijectionAt)
open Stem
variable {G : Arithmetic (base 0) (base 1)} {N : Stem (base 1) → Value P}
    {π : Projection R P} {x y : Point} {s t : Stem (base 1)} {p : P}
open Iteration.Prescribe (LabelsAt FinitePart Combined extension_min extension_refl)
namespace Bottom
variable {I J V X : Type} {L : LabelsAt P V} {Z : J → Stem (base 1) → Value P}
    {pick : I × Bool ↪ J}
open Iteration (Raw Plan)
variable {t : TreesAt G Z}

variable {a b : Raw (trees t L X pick)} {w v z : Box L X I Z}

theorem Packed.node (h : Packed w a) (u : z ≤ w) (i : I) (m : i ∈ a.supp) :
    z.first.2.val i = some (a.side i) ∧
    ∃ s, Marks (t.displayed (place a i)) (a.node i) s z.first.1.1.first ∧
      ∃ n : place a i ∈ z.supp, z.node ⟨_,n⟩ ≤ s := by
  obtain ⟨e,n,d⟩ := h.2.2 _ m
  have hi : i ∈ w.first.2.supp := by simp [Cohen.supp,e]
  exact ⟨(u.1.2 i hi).trans e,_,d.down u.1.1.1.1,u.2 _ n⟩

theorem Packed.hit (h : Packed w a) (g : Packed v b) (u : z ≤ w) (d : z ≤ v)
    (i : I) (m : i ∈ a.supp) (n : i ∈ b.supp) :
    a.side i = b.side i ∧ ∃ y,
      ((trees t L X pick i (a.side i)).rel y (a.node i)).atCond z.first.1 ∧
      ((trees t L X pick i (b.side i)).rel y (b.node i)).atCond z.first.1 := by
  obtain ⟨l,s,e,j,sj⟩ := h.node u i m
  obtain ⟨k,r,f,o,ro⟩ := g.node d i n
  have eq := Option.some.inj (l.symm.trans k)
  have same : place b i = place a i := by simp [place,eq]
  have same' : (⟨place b i,o⟩ : z.supp) = ⟨place a i,j⟩ := Subtype.ext same
  rw [same'] at ro
  rw [same] at f
  refine ⟨eq,?_⟩
  rw [← eq]
  rcases le_total s.ht r.ht with b|b
  · exact ⟨_,(f.compare e).mpr (sj.2.compare ro.2 b),(f.compare f).mpr le_rfl⟩
  · exact ⟨_,(e.compare e).mpr le_rfl,(e.compare f).mpr (ro.2.compare sj.2 b)⟩

theorem Packed.merge (h : Packed w a) (g : Packed v b) (u : z ≤ w) (d : z ≤ v) :
    ∃ y ≤ a, y ≤ b ∧ y.base = z.first.1 ∧ y.supp = a.supp ∪ b.supp := by
  classical
  let T := trees t L X pick
  have ex (i : I) : ∃ x,
      (i ∈ a.supp → ((T i (a.side i)).rel x (a.node i)).atCond z.first.1) ∧
      (i ∈ b.supp → ((T i (b.side i)).rel x (b.node i)).atCond z.first.1) := by
    by_cases m : i ∈ a.supp
    · by_cases n : i ∈ b.supp
      · obtain ⟨_,x,l,k⟩ := h.hit g u d _ m n
        exact ⟨x,fun _ => l,fun _ => k⟩
      · exact ⟨a.node i,fun _ => (T _ _).refl _ _,fun q => (n q).elim⟩
    · exact ⟨b.node i,fun q => (m q).elim,fun _ => (T _ _).refl _ _⟩
  choose f l k using ex
  let y : Raw T := ⟨z.first.1,_,a.fin.union b.fin,
    fun i => if i ∈ a.supp then a.side i else b.side i,f⟩
  refine ⟨y,⟨u.1.1.trans h.1,subset_union_left,fun i hi => ⟨ite_eq_left hi,l _ hi⟩⟩,
    ⟨d.1.1.trans g.1,subset_union_right,fun i hi => ⟨?_,k _ hi⟩⟩,rfl,rfl⟩
  by_cases r : i ∈ a.supp
  · exact (ite_eq_left r).trans (h.hit g u d i r hi).1
  · exact ite_eq_right r

variable [LinearOrder I] {D : Plan (trees t L X pick)}

theorem Packed.joint {a b : D.Cond} (h : Packed w a.val) (g : Packed v b.val)
    (u : z ≤ w) (d : z ≤ v) :
    ∃ y ≤ a, y ≤ b ∧ y.val.base = z.first.1 ∧ y.val.supp = a.val.supp ∪ b.val.supp := by
  obtain ⟨y,l,k,e,s⟩ := h.merge g u d
  have valid : Iteration.Valid D.terms y := by
    intro i m
    rw [s] at m
    exact m.elim (a.property.inherit_at l) (b.property.inherit_at k)
  exact ⟨⟨y,valid⟩,l,k,e,s⟩

end Bottom
end Continuum.Preparation
end
