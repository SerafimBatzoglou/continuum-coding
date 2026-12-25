import Continuum.TrackedUnions

/-! # Following labels through antichains of preceding conditions -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


namespace Stage
variable {a c d : Stage P θ ρ I} {u : Set I} {τ : Cardinal.{0}}
local notation "G" => ranked P θ ρ I

abbrev Tag (θ : Cardinal.{0}) := Index θ × Index θ

abbrev Lines (P : Type) [Preorder P] (θ ρ : Cardinal.{0}) {I : Type} (u : Set I) :=
  u → Tag θ → Path P ρ

def Valid (c : Stage P θ ρ I) (X : Lines P θ ρ u) :=
  ∀ b l, Through c.first c.height (c.top b.val) (X b l)

structure Trace (a : Stage P θ ρ I) (u : Set I) where
  front : (ranked P θ ρ I).Front a
  line : Stage P θ ρ I → Lines P θ ρ u
  valid : ∀ c ∈ front.labels, Valid c (line c)

variable {F : Trace a u} {X : Lines P θ ρ u}

def Continues (t : Index θ) (F : Trace a u) (c : Stage P θ ρ I) (X : Lines P θ ρ u) :=
  ∀ d ∈ F.front.labels, ∀ q ≤ c.first, q ≤ d.first → ∀ b l, l.1 ≤ t →
    Agree q d.height (F.line d b l) (X b l)

variable [LinearOrder J] {H : J → Trace a u} {time : J → Index θ}

structure History (time : J → Index θ) (H : J → Trace a u) : Prop where
  ordered : Ranked.Chain fun i => (H i).front
  follows : ∀ i j, i < j → ∀ c ∈ (H j).front.labels, Continues (time i) (H i) c ((H j).line c)

def old (time : J → Index θ) (H : J → Trace a u) (c : Stage P θ ρ I) (b : u) (l : Tag θ)
    (h : Index ρ) (x : Path P ρ) (q : P) :=
  q ≤ c.first ∧ ∃ j, l.1 ≤ time j ∧ ∃ d ∈ (H j).front.labels, q ≤ d.first ∧
    d.height = h ∧ (H j).line d b l = x

def Above (H : J → Trace a u) (c : Stage P θ ρ I) :=
  ∀ j d, d ∈ (H j).front.labels → (G).Beyond c d

theorem History.prefixes (v : History time H) (sub : u ⊆ a.support) (up : Above H c)
    (b : u) (l : Tag θ) : Prefixes c.first c.height (c.top b.val) (old time H c b l) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro i x q r k ⟨d,j,t,e,m,y,z⟩
    exact ⟨k.trans d,j,t,e,m,k.trans y,z⟩
  · rintro _ _ q ⟨w,j,_,d,m,y,rfl,rfl⟩
    exact (up j d m ⟨q,w,y⟩).1.le
  · rintro q w _ _ ⟨_,j,t,d,m,y,rfl,rfl⟩
    have e : c.move q w ≤ d := (up j d m ⟨q,w,y⟩).2 _ (c.move_le q w) y
    have z := ((H j).front.below d m).1
    exact (e.same b.val (z.supp (sub b.property)) q le_rfl _).mp
      (((H j).valid d m b l).down y)
  rintro q _ _ _ _ _ ⟨_,i,s,d,m,w,rfl,rfl⟩ ⟨_,j,t,e,n,y,rfl,rfl⟩
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact (v.follows i j lt e n d m q y w b l s).cut (min_le_left _ _)
  · obtain rfl := (H i).front.unique d m e n ⟨q,w,y⟩
    exact .refl _ _ _
  exact (v.follows j i lt d m e n q w y b l t).symm.cut (min_le_right _ _)



omit [LinearOrder J] in
theorem few_old (bd : Bounded θ P) (sz : #J < θ) (ca : c ≤ a) (b : u) (l : Tag θ) :
    Few c.first θ (fun i q => ∃ x, old time H c b l i x q) := by
  intro q w
  let A j (d : Stage P θ ρ I) r := d ∈ (H j).front.labels ∧ r ≤ d.first
  obtain ⟨p,v,S,small,many⟩ := bd.dense (p := q) sz (F := A) (by
    intro j r d
    obtain ⟨e,m,z,k,t⟩ := (H j).front.pred r ((d.trans w).trans ca.first)
    exact ⟨z,k,e,m,t⟩) (fun _ _ _ _ d m => ⟨m.1,d.trans m.2⟩)
  refine ⟨p,v,height '' S,mk_image_le.trans_lt small,?_⟩
  rintro r d _ ⟨_,_,j,_,e,n,k,rfl,rfl⟩
  obtain ⟨z,u,f,g,y,t⟩ := many j r d
  obtain rfl := (H j).front.unique e n f y ⟨z,u.trans k,t⟩
  exact mem_image_of_mem _ g

theorem History.extend (v : History time H) (s : Resources P θ ρ) (reg : RegularHeight ρ)
    (sub : u ⊆ a.support) (sz : #J < θ) (ca : c ≤ a) (up : Above H c) :
    ∃ X : Lines P θ ρ u, Valid c X ∧ ∀ j, Continues (time j) (H j) c X := by
  choose X valid follows using fun b l =>
    (v.prefixes sub up b l).extend (c.good b.val (ca.supp (sub b.property))) reg
      (few_old s.bounded sz ca b l)
  exact ⟨X,valid,fun j d m q w y b l t => follows b l q w _ _ ⟨w,j,t,d,m,y,rfl,rfl⟩⟩

end Stage
end Continuum.Preparation.Batch.Grove
end
