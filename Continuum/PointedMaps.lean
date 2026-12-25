import Continuum.PointedRows

/-! # Recovering the map on precisely the certified rectangle -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)
open Pointed (origin pairs)
open Template.Boolean (rowCert powerDomain topSet smallDomain)
variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}

variable {f : Obj P} {g h : Points m → Obj P} {i j : Points m}

theorem top_entry (i : Points m) (p : P) :
    (pointAt P i ∈ᴮ topSet P m).atCond p := by
  rw [Template.Boolean.top_family]
  exact family_entry _ i _

theorem top_local (h : (x ∈ᴮ topSet P m).atCond p) :
    dense p fun q => ∃ i : Points m, (x =ᴮ pointAt P i).atCond q := by
  rw [Template.Boolean.top_family] at h
  exact (family_mem ..).mp h

def Separated (p : P) (g : α → Obj P) :=
  ∀ i j, ∀ q ≤ p, (g i =ᴮ g j).atCond q → i = j

def edges (g : α → Obj P) (i j : α) := g i ∈ᴮ g j

structure OnGraph (p : P) (g : Points m → Obj P) (z f : Obj P) : Prop where
  image : ∀ i, (g i ∈ᴮ z).atCond p
  onto : ∀ x : Obj P, ∀ q ≤ p, (x ∈ᴮ z).atCond q →
    dense q fun r => ∃ i, (x =ᴮ g i).atCond r
  links : ∀ (i : Points m) (x : Obj P), ∀ q ≤ p, (x ∈ᴮ z).atCond q →
    ((bSet.pair (pointAt P i) x ∈ᴮ f).atCond q ↔ (x =ᴮ g i).atCond q)

theorem on_graph (b : (bij (topSet P m) z f).atCond p) :
    ∃ g : Points m → Obj P, Separated p g ∧ OnGraph p g z f := by
  have choose (i : Points m) : ∃ y : Obj P, (y ∈ᴮ z).atCond p ∧
      (bSet.pair (pointAt P i) y ∈ᴮ f).atCond p := by
    have t := b.1
    simp only [total,all_at,imp,imp_at] at t
    have a := t _ p le_rfl (top_entry i p)
    obtain ⟨y,e⟩ := maximum_principle (fun y : Obj P =>
      y ∈ᴮ z ⊓ bSet.pair (pointAt P i) y ∈ᴮ f) (by
        intro u v q h
        exact ⟨mem_subst h.1 (eq_refl _ _) h.2.1,
          mem_subst (pair_of_eq (eq_refl _ _) h.1) (eq_refl _ _) h.2.2⟩)
    rw [e] at a
    exact ⟨y,a⟩
  choose g mem hit using choose
  have uniq (i : Points m) (x : Obj P) (q : P) (l : q ≤ p) (a : (x ∈ᴮ z).atCond q)
      (w : (bSet.pair (pointAt P i) x ∈ᴮ f).atCond q) : (x =ᴮ g i).atCond q := by
    have t := b.2.2.1
    simp only [all_at,imp,imp_at] at t
    exact t _ q l (top_entry i q) x q le_rfl a (g i) q le_rfl (Value.down _ l (mem i))
      q le_rfl w q le_rfl (Value.down _ l (hit i))
  refine ⟨g,?_,mem,?_,fun i x q l a => ⟨uniq i x q l a,fun e =>
    mem_subst (pair_of_eq (eq_refl _ _) (eq_flip e)) (eq_refl _ _) (Value.down _ l (hit i))⟩⟩
  · intro i j q l e
    have t := b.2.2.2
    simp only [all_at,imp,imp_at] at t
    exact slot_eq (t _ q l (Value.down _ l (mem j)) _ q le_rfl (top_entry i q)
      _ q le_rfl (top_entry j q) q le_rfl
      (mem_subst (pair_of_eq (eq_refl _ _) e) (eq_refl _ _) (Value.down _ l (hit i)))
      q le_rfl (Value.down _ l (hit j)))
  · intro x q l a r d
    have t := b.2.1
    simp only [all_at,imp,imp_at,some_at] at t
    obtain ⟨u,c,y,h,w⟩ := t x q l a r d
    obtain ⟨s,k,i,e⟩ := top_local h u le_rfl
    exact ⟨s,k.trans c,i,uniq i x s (k.trans (c.trans (d.trans l)))
      (Value.down _ (k.trans (c.trans d)) a)
      (mem_subst (pair_of_eq e (eq_refl _ _)) (eq_refl _ _) (Value.down _ k w))⟩



theorem OnGraph.hit (u : OnGraph p g z f) (i : Points m) :
    (bSet.pair (pointAt P i) (g i) ∈ᴮ f).atCond p :=
  (u.links _ _ p le_rfl (u.image i)).mpr (eq_refl _ p)

theorem OnGraph.bijection (u : OnGraph p g z f) (a : Separated p g) :
    (bij (topSet P m) z f).atCond p := by
  simp only [bij,total,inf_at,all_at,imp,imp_at,some_at]
  refine ⟨?_,?_,?_,?_⟩
  · intro x q l b r d
    obtain ⟨s,k,i,e⟩ := top_local b r d
    have sp := k.trans (d.trans l)
    exact ⟨s,k,g i,Value.down _ sp (u.image i),
      mem_subst (pair_of_eq (eq_flip e) (eq_refl _ _)) (eq_refl _ _) (Value.down _ sp (u.hit i))⟩
  · intro x q l b r d
    obtain ⟨s,k,i,e⟩ := u.onto x q l b r d
    exact ⟨s,k,_,top_entry i s,(u.links i _ s (k.trans (d.trans l))
      (Value.down _ (k.trans d) b)).mpr e⟩
  · intro x q l b y r d c w s k e t j v h o lnk
    apply Value.regular
    intro n hn
    obtain ⟨m,mn,i,eq⟩ := top_local b n (hn.trans (o.trans (j.trans (k.trans d))))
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
    obtain ⟨m,mn,i,eq⟩ := top_local c n (hn.trans (o.trans (j.trans k)))
    obtain ⟨a',am,i',eq'⟩ := top_local e m (mn.trans (hn.trans (o.trans j)))
    have at' := am.trans (mn.trans (hn.trans o))
    have aq := at'.trans (j.trans (k.trans d))
    have ap := aq.trans l
    have first := (u.links i _ _ ap (Value.down _ aq b)).mp
      (mem_subst (pair_of_eq (Value.down _ am eq) (eq_refl _ _)) (eq_refl _ _) (Value.down _ at' v))
    have last := (u.links i' _ _ ap (Value.down _ aq b)).mp
      (mem_subst (pair_of_eq eq' (eq_refl _ _)) (eq_refl _ _) (Value.down _ (am.trans (mn.trans hn)) lnk))
    obtain rfl := a i i' _ ap (eq_trans (eq_flip first) last)
    exact ⟨a',am.trans mn,eq_trans (Value.down _ am eq) (eq_flip eq')⟩

theorem OnGraph.edge (u : OnGraph p g z f) :
    Presents p (fun i j => imageLt z f (pointAt P i) (pointAt P j)) (edges g) := by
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



theorem OnGraph.range (u : OnGraph p g z f) : (z =ᴮ family g).atCond p := by
  rw [Internal.eq_iff]
  intro x q l
  rw [family_mem]
  refine ⟨u.onto x q l,fun h => Value.regular _ ?_⟩
  intro r b
  obtain ⟨s,k,i,e⟩ := h r b
  exact ⟨s,k,mem_subst (eq_flip e) (eq_refl _ _) (Value.down _ (k.trans (b.trans l)) (u.image i))⟩

theorem transfer_transitive (t : TransitiveAt x p) (e : (x =ᴮ z).atCond p) : TransitiveAt z p := by
  intro a b q l h w
  have d := Value.down _ l e
  exact mem_subst (eq_refl _ _) d (t a b q l (mem_subst (eq_refl _ _) (eq_flip d) h) w)

structure RealizesRelation (p : P) (R : α → α → Value P) (g : α → Obj P) : Prop where
  inj : Separated p g
  tr : TransitiveAt (family g) p
  rel : Presents p R (edges g)

theorem RealizesRelation.mono {R : α → α → Value P} {u : α → Obj P}
    (d : RealizesRelation p R u) (l : q ≤ p) : RealizesRelation q R u :=
  ⟨fun i j _ k => d.inj i j _ (k.trans l),fun a b _ k => d.tr a b _ (k.trans l),d.rel.mono l⟩

theorem respects_iff :
    (respects m r z f).atCond p ↔
    Presents p (relation m r) (fun i j => imageLt z f (pointAt P i) (pointAt P j)) := by
  simp only [respects,all_at,Compiled.agree_at,Presents,Same]

end Continuum.FiniteHeight.Values
end
