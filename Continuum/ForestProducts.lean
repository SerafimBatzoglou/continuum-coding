import Continuum.TupleReadings

/-! # The full product chain condition for arbitrary names over the preliminary forcing -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {R : Type} [Preorder R] {τ : Cardinal.{0}} {G : Ranked R P ρ}
    {a c d : R} {u : Set I}

variable {L : I → Levels P θ ρ} {X Y : u → Node θ ρ → Value P}

def Overlap (L : I → Levels P θ ρ) (X Y : u → Node θ ρ → Value P) (p : P) :=
  ∀ b : u, ∀ q ≤ p, ∃ r ≤ q, ∃ v w, (X b v).atCond r ∧ (Y b w).atCond r ∧
    Agree r (min v.1 w.1) (branchAt (L b.val) v) (branchAt (L b.val) w)

theorem Overlap.symm (h : Overlap L X Y p) : Overlap L Y X p := by
  intro b q d
  obtain ⟨r,l,v,w,x,y,z⟩ := h b q d
  exact ⟨r,l,w,v,y,x,by rw [min_comm]; exact z.symm⟩

theorem ExtendsTuple.overlap {Z : u → Path P ρ} (m : ExtendsTuple L X h Z p)
    (n : ExtendsTuple L Y h Z p) : Overlap L X Y p := by
  intro b q l
  obtain ⟨r,d,v,_,y,g⟩ := m b q l
  obtain ⟨z,e,w,_,t,h⟩ := n b r (d.trans l)
  exact ⟨z,e.trans d,v,w,Value.down _ e y,t,
    ((g.down e).cut (min_le_left _ _)).trans (h.symm.cut (min_le_right _ _))⟩

def ProductCC (L : I → Levels P θ ρ) :=
  ∀ u : Set I, #u < θ → ∀ (X : Index ρ → u → Node θ ρ → Value P) p,
    (∀ j b, (⨆ v, X j b v).atCond p) → ∃ q ≤ p, ∃ j k, j < k ∧ Overlap L (X j) (X k) q

namespace Stage
variable {a c d : Stage P θ ρ I}
    {B : I → Levels (Stage P θ ρ I) θ ρ}
    {Z : u → Node θ ρ → Value (Stage P θ ρ I)}
local notation "π₁" => prior P θ ρ I
local notation "J₁" => ranked P θ ρ I

def Represents (B : I → Levels (Stage P θ ρ I) θ ρ)
    (Z : u → Node θ ρ → Value (Stage P θ ρ I)) (c : Stage P θ ρ I) (Y : Tuple P ρ u) :=
  ExtendsTuple B Z c.height (fun b => project π₁ (Y b)) c

theorem represents (s : Resources P θ ρ) (f : (J₁).Fuses τ)
    (disp : ∀ b, Displays b (B b)) (sub : u ⊆ c.support) (sz : #u < ρ)
    (tot : ∀ b, (⨆ v, Z b v).atCond c) :
    ∃ d ≤ c, ∃ Y, Present d Y ∧ Represents B Z d Y := by
  have bd : Bounded ρ (Stage P θ ρ I) := by
    have e : Bounded (Order.succ τ) (Stage P θ ρ I) :=
      bound_succ f.inf (f.collect le_rfl f.coll)
    rwa [← f.succ] at e
  obtain ⟨a,k,h,m⟩ := bounded_nodes bd f.reg sz tot
  obtain ⟨x,l,_,_,high⟩ := enlarge s a (le_max_left a.height h) Subset.rfl a.small
  have xu := sub.trans (l.trans k).supp
  obtain ⟨V,g,v⟩ := pick_paths (p := x) (L := B) (X := Z)
    (M := fun b => projectLevel π₁ (x.top b.val)) (h := x.height)
    (fun b => disp b.val x (xu b.property)) (by
      intro b r d
      obtain ⟨z,e,o,j,w⟩ := m b r (d.trans l)
      exact ⟨z,e,o,j.le.trans ((le_max_right _ _).trans_eq high.symm),w⟩)
  obtain ⟨y,d,Y,z⟩ := read_paths f sz x.height V x
  have t (b : u) : Through y.first x.height (y.top b.val) (Y b) :=
    (d.same b.val (xu b.property) _ le_rfl _).mp
      (through_iff.mp (((g b).down d).change (z b)))
  choose U good ext using fun b =>
    (t b).extend (y.good b.val (d.supp (xu b.property))) f.reg s.inf d.height
  exact ⟨y,d.trans (l.trans k),U,good,
    v.further d d.height (fun b => (z b).trans (agree_iff.mpr (ext b)))⟩

theorem full_cc (s : Resources P θ ρ) (f : (J₁).Fuses τ)
    (reg : θ.IsRegular) (gap : θ < ρ) (disp : ∀ b, Displays b (B b)) : ProductCC B := by
  intro u sz X p tot
  have small := sz.trans gap
  have us : #(p.support ∪ u : Set I) < ρ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt f.reg.unct.le p.small small)
  obtain ⟨a,le,_,eq,_⟩ := enlarge s p le_rfl subset_union_left us
  have sub : u ⊆ a.support := eq.symm ▸ subset_union_right
  by_contra bad
  apply Decisions.impossible (a := a) (A := fun j => Represents B (X j)) _ s f reg gap sub sz
  constructor
  · intro j c ca
    exact represents s f disp (sub.trans ca.supp) small
      (fun b => Value.down _ (ca.trans le) (tot j b))
  · intro j c d Y Z l _ h e
    exact ExtendsTuple.further h l l.height (fun b => agree_iff.mpr (e b))
  intro j k d Y l _ v w
  have e := ExtendsTuple.overlap v w
  rcases lt_trichotomy j k with t|t|t
  · exact False.elim (bad ⟨d,l.trans le,j,k,t,e⟩)
  · exact t
  exact False.elim (bad ⟨d,l.trans le,k,j,t,e.symm⟩)

end Stage

end Continuum.Preparation.Batch.Grove
end
