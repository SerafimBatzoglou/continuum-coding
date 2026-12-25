import Continuum.RaisedAddressesValue
import Continuum.PointedMaps

/-! # Recovering arbitrary named maps on adjusted initial segments -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}

open Set StationaryName
open Iteration.Final (Same reads reads_iff)
open Values (Separated edges Presents RealizesRelation)
variable {κ μ : Cardinal.{0}} {I J : Type} {x y z f : Obj P}

/-- A ground indexing of the members, allowing arbitrary names on each cone. -/
structure Listing (P I : Type) [Preorder P] [Nonempty P] extends Coordinates P I where
  set : Obj P
  entry : ∀ i p, (point i ∈ᴮ set).atCond p
  localize : ∀ {x : Obj P} {p}, (x ∈ᴮ set).atCond p →
    dense p fun q => ∃ i, (x =ᴮ point i).atCond q

def whole (P : Type) [Preorder P] [Nonempty P] (κ : Cardinal.{0}) :
    Listing P (Continuum.Index κ) where
  toCoordinates := Coordinates.ord P κ.ord
  set := ground P κ.ord
  entry i p := mem_lt i.toOrd.property p
  localize := by
    intro x p h
    rw [ground_eq] at h
    exact (family_mem ..).mp h

def cut (P : Type) [Preorder P] [Nonempty P] (j : Continuum.Index κ) :
    Listing P (Iio j) where
  toCoordinates := part (Coordinates.ord P κ.ord) (fun i => i < j)
  set := pointAt P j
  entry := by
    intro i p
    change (pointAt P i.val ∈ᴮ pointAt P j).atCond p
    rw [at_rank,at_rank]
    exact mem_lt (Continuum.Index.rank_lt_rank.mpr i.property) p
  localize := by
    intro x p h q l
    rw [at_rank] at h
    obtain ⟨r,d,b,k,e⟩ := (mem_ground ..).mp h q l
    let i := Continuum.Index.ofOrd b (k.trans (Continuum.Index.rank_lt j))
    have eq : Continuum.Index.rank i = b := Continuum.Index.rank_ofOrd _
    refine ⟨r,d,⟨i,Continuum.Index.rank_lt_rank.mp (eq.trans_lt k)⟩,?_⟩
    change (x =ᴮ pointAt P i).atCond r
    rwa [at_rank,eq]

variable {A : Listing P I} {B : Listing P J} {g : I → Obj P}

structure OnGraph (A : Listing P I) (p : P) (g : I → Obj P) (z f : Obj P) : Prop where
  image : ∀ i, (g i ∈ᴮ z).atCond p
  onto : ∀ x : Obj P, ∀ q ≤ p, (x ∈ᴮ z).atCond q →
    dense q fun r => ∃ i, (x =ᴮ g i).atCond r
  links : ∀ (i : I) (x : Obj P), ∀ q ≤ p, (x ∈ᴮ z).atCond q →
    ((bSet.pair (A.point i) x ∈ᴮ f).atCond q ↔ (x =ᴮ g i).atCond q)

theorem on_graph (b : (bij (A.set) z f).atCond p) :
    ∃ g : I → Obj P, Separated p g ∧ OnGraph A p g z f := by
  have choose (i : I) : ∃ y : Obj P, (y ∈ᴮ z).atCond p ∧
      (bSet.pair (A.point i) y ∈ᴮ f).atCond p := by
    have t := b.1
    simp only [total,all_at,imp,imp_at] at t
    have a := t _ p le_rfl (A.entry i p)
    obtain ⟨y,e⟩ := maximum_principle (fun y : Obj P =>
      y ∈ᴮ z ⊓ bSet.pair (A.point i) y ∈ᴮ f) (by
        intro u v q h
        exact ⟨mem_subst h.1 (eq_refl _ _) h.2.1,
          mem_subst (pair_of_eq (eq_refl _ _) h.1) (eq_refl _ _) h.2.2⟩)
    rw [e] at a
    exact ⟨y,a⟩
  choose g mem hit using choose
  have uniq (i : I) (x : Obj P) (q : P) (l : q ≤ p) (a : (x ∈ᴮ z).atCond q)
      (w : (bSet.pair (A.point i) x ∈ᴮ f).atCond q) : (x =ᴮ g i).atCond q := by
    have t := b.2.2.1
    simp only [all_at,imp,imp_at] at t
    exact t _ q l (A.entry i q) x q le_rfl a (g i) q le_rfl (Value.down _ l (mem i))
      q le_rfl w q le_rfl (Value.down _ l (hit i))
  refine ⟨g,?_,mem,?_,fun i x q l a => ⟨uniq i x q l a,fun e =>
    mem_subst (pair_of_eq (eq_refl _ _) (eq_flip e)) (eq_refl _ _) (Value.down _ l (hit i))⟩⟩
  · intro i j q l e
    have t := b.2.2.2
    simp only [all_at,imp,imp_at] at t
    exact A.apart (t _ q l (Value.down _ l (mem j)) _ q le_rfl (A.entry i q)
      _ q le_rfl (A.entry j q) q le_rfl
      (mem_subst (pair_of_eq (eq_refl _ _) e) (eq_refl _ _) (Value.down _ l (hit i)))
      q le_rfl (Value.down _ l (hit j)))
  · intro x q l a r d
    have t := b.2.1
    simp only [all_at,imp,imp_at,some_at] at t
    obtain ⟨u,c,y,h,w⟩ := t x q l a r d
    obtain ⟨s,k,i,e⟩ := A.localize h u le_rfl
    exact ⟨s,k.trans c,i,uniq i x s (k.trans (c.trans (d.trans l)))
      (Value.down _ (k.trans (c.trans d)) a)
      (mem_subst (pair_of_eq e (eq_refl _ _)) (eq_refl _ _) (Value.down _ k w))⟩

theorem OnGraph.hit (u : OnGraph A p g z f) (i : I) :
    (bSet.pair (A.point i) (g i) ∈ᴮ f).atCond p :=
  (u.links _ _ p le_rfl (u.image i)).mpr (eq_refl _ p)

theorem OnGraph.bijection (u : OnGraph A p g z f) (a : Separated p g) :
    (bij (A.set) z f).atCond p := by
  simp only [bij,total,inf_at,all_at,imp,imp_at,some_at]
  refine ⟨?_,?_,?_,?_⟩
  · intro x q l b r d
    obtain ⟨s,k,i,e⟩ := A.localize b r d
    have sp := k.trans (d.trans l)
    exact ⟨s,k,g i,Value.down _ sp (u.image i),
      mem_subst (pair_of_eq (eq_flip e) (eq_refl _ _)) (eq_refl _ _) (Value.down _ sp (u.hit i))⟩
  · intro x q l b r d
    obtain ⟨s,k,i,e⟩ := u.onto x q l b r d
    exact ⟨s,k,_,A.entry i s,(u.links i _ s (k.trans (d.trans l))
      (Value.down _ (k.trans d) b)).mpr e⟩
  · intro x q l b y r d c w s k e t j v h o lnk
    apply Value.regular
    intro n hn
    obtain ⟨m,mn,i,eq⟩ := A.localize b n (hn.trans (o.trans (j.trans (k.trans d))))
    have mt := mn.trans (hn.trans o)
    have ms := mt.trans j
    have mr := ms.trans k
    have mp := mr.trans (d.trans l)
    exact ⟨m,mn,eq_trans
      ((u.links i _ _ mp (Value.down _ mr c)).mp (mem_subst (pair_of_eq eq (eq_refl _ _))
        (eq_refl _ _) (Value.down _ mt v)))
      (eq_flip ((u.links i _ _ mp (Value.down _ ms e)).mp (mem_subst (pair_of_eq eq (eq_refl _ _))
        (eq_refl _ _) (Value.down _ (mn.trans hn) lnk))))⟩
  · intro y q l b x r d c w s k e t j v h o lnk
    apply Value.regular
    intro n hn
    obtain ⟨m,mn,i,eq⟩ := A.localize c n (hn.trans (o.trans (j.trans k)))
    obtain ⟨a',am,i',eq'⟩ := A.localize e m (mn.trans (hn.trans (o.trans j)))
    have at' := am.trans (mn.trans (hn.trans o))
    have aq := at'.trans (j.trans (k.trans d))
    have ap := aq.trans l
    have first := (u.links i _ _ ap (Value.down _ aq b)).mp
      (mem_subst (pair_of_eq (Value.down _ am eq) (eq_refl _ _)) (eq_refl _ _) (Value.down _ at' v))
    have last := (u.links i' _ _ ap (Value.down _ aq b)).mp
      (mem_subst (pair_of_eq eq' (eq_refl _ _)) (eq_refl _ _) (Value.down _ (am.trans (mn.trans hn)) lnk))
    obtain rfl := a i i' _ ap (eq_trans (eq_flip first) last)
    exact ⟨a',am.trans mn,eq_trans (Value.down _ am eq) (eq_flip eq')⟩

theorem OnGraph.edge (u : OnGraph A p g z f) :
    Values.Presents p (fun i j => imageLt z f (A.point i) (A.point j)) (edges g) := by
  intro i j q l
  constructor
  · intro e
    apply Value.regular
    intro r b
    obtain ⟨s,k,x,h,w⟩ := (some_at ..).mp e r b
    obtain ⟨t,d,y,c,v,a,m⟩ := (some_at ..).mp w s le_rfl
    have tp := d.trans (k.trans (b.trans l))
    exact ⟨t,d.trans k,mem_subst ((u.links i _ t tp (Value.down _ d h)).mp v)
      ((u.links j _ t tp c).mp a) m⟩
  · intro e
    exact pick_at (g i) ⟨Value.down _ l (u.image i),pick_at (g j) ⟨Value.down _ l (u.image j),
      Value.down _ l (u.hit i),Value.down _ l (u.hit j),e⟩⟩

theorem OnGraph.range (u : OnGraph A p g z f) : (z =ᴮ family g).atCond p := by
  rw [Internal.eq_iff]
  intro x q l
  rw [family_mem]
  refine ⟨u.onto x q l,fun h => Value.regular _ ?_⟩
  intro r b
  obtain ⟨s,k,i,e⟩ := h r b
  exact ⟨s,k,mem_subst (eq_flip e) (eq_refl _ _) (Value.down _ (k.trans (b.trans l)) (u.image i))⟩

end Continuum.FiniteHeight.Raised
end
