import Continuum.RaisedSegments

/-! # Selecting the least element outside all previous ranks -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Preparation.Batch (width infinite height_le)
open Template Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : NodeAt (m+1) → Obj P → Value P}
    {x y z : Obj P} {i j : NodeAt (m+1)}

namespace ListAt

def clean (D : Obj P → Value P) (G : NodeAt (m+1) → Obj P → Value P) : NodeAt (m+1) → Obj P → Value P :=
  wellFounded_lt.fix (C := fun _ : NodeAt (m+1) => Obj P → Value P) fun i h =>
    Least G (fun x => D x ⊓ (⨆ j : Set.Iio i, h j.val j.property x)ᶜ)

def available (D : Obj P → Value P) (G : NodeAt (m+1) → Obj P → Value P) (i : NodeAt (m+1)) (x : Obj P) :=
  D x ⊓ (initial (clean D G) i x)ᶜ

theorem clean_eq : clean D G i = Least G (available D G i) :=
  WellFounded.fix_eq _ _ _

theorem clean_valid (h : (clean D G i x).atCond q) : (available D G i x).atCond q := by
  rw [clean_eq] at h
  exact h.1

theorem clean_earliest (h : (clean D G i x).atCond q) (b : (available D G i y).atCond q) :
    ¬ (earlier G y x).atCond q := by
  rw [clean_eq] at h
  exact fun e => h.2 q le_rfl (pick_at y ⟨b,e⟩)

theorem remains (l : i ≤ j) (h : (available D G j x).atCond q) :
    (available D G i x).atCond q := by
  refine ⟨h.1,fun r d w => ?_⟩
  obtain ⟨s,k,u,b,v⟩ := initial_at.mp w r le_rfl
  exact h.2 s (k.trans d) (pick_at (⟨u,b.trans_le l⟩ : Set.Iio j) v)

variable (a : ListAt p D G)
include a

theorem substitute (l : q ≤ p) (e : (x =ᴮ y).atCond q) (h : (D x).atCond q) :
    (D y).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,g⟩ := (some_at ..).mp (a.onto x q l h) r d
  have sp := k.trans (d.trans l)
  exact ⟨s,k,a.valid i y s sp (a.ext i x y s sp g (Value.down _ (k.trans d) e))⟩

theorem earlier_subst (l : q ≤ p) (e : (x =ᴮ y).atCond q)
    (h : (earlier G z x).atCond q) : (earlier G z y).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,b,f⟩ := (some_at ..).mp h r d
  have sp := k.trans (d.trans l)
  have eq := Value.down _ (k.trans d) e
  refine ⟨s,k,pick_at i ⟨b,a.ext i _ _ s sp f.1 eq,?_⟩⟩
  intro t v m
  obtain ⟨u,o,j,w,g⟩ := initial_at.mp m t le_rfl
  have us := o.trans v
  exact (first_at.mp f).2 _ w _ us (a.ext j _ _ _ (us.trans sp) g (eq_flip (Value.down _ us eq)))

theorem clean_ext (i : NodeAt (m+1)) (l : q ≤ p) (h : (clean D G i x).atCond q)
    (e : (x =ᴮ y).atCond q) : (clean D G i y).atCond q := by
  induction i using (wellFounded_lt (α := NodeAt (m+1))).induction generalizing q x y with
  | h i ih =>
    rw [clean_eq] at h ⊢
    refine ⟨⟨a.substitute l e h.1.1,?_⟩,?_⟩
    · intro r d v
      obtain ⟨s,k,j,b,t⟩ := initial_at.mp v r le_rfl
      have w := k.trans d
      exact h.1.2 s w (pick_at (⟨j,b⟩ : Set.Iio i)
        (ih j b (w.trans l) t (eq_flip (Value.down _ w e))))
    · intro r d v
      obtain ⟨s,k,z,b,t⟩ := (some_at ..).mp v r le_rfl
      have w := k.trans d
      exact h.2 s w (pick_at z ⟨b,a.earlier_subst (w.trans l) (eq_flip (Value.down _ w e)) t⟩)

theorem clean_single (l : q ≤ p) (h : (clean D G i x).atCond q)
    (k : (clean D G i y).atCond q) : (x =ᴮ y).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,v,h'|h'⟩ := a.total l (clean_valid h).1 (clean_valid k).1 r d
  · have u := v.trans d
    exact (clean_earliest (Value.down _ u k) (Value.down _ u (clean_valid h)) h').elim
  obtain ⟨t,b,e|e⟩ := h' s le_rfl
  · exact ⟨t,b.trans v,e⟩
  have u := b.trans (v.trans d)
  exact (clean_earliest (Value.down _ u h) (Value.down _ u (clean_valid k)) e).elim

theorem clean_total (cap : CollectsAt (width m) P) (i : NodeAt (m+1)) :
    (⨆ x, clean D G i x).atCond p := by
  have ne := a.misses cap (short i) (fun j => clean D G j.val)
    (fun _ _ _ _ l => a.clean_single l)
  have b := a.least le_rfl (available D G i)
    (show (⨆ x, D x ⊓ available D G i x).atCond p from by
      simp only [available,← inf_assoc,inf_idem]
      exact ne)
  rw [clean_eq]
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,d,x,_,t⟩ := (some_at ..).mp b q l
  exact ⟨r,d,x,t⟩

end ListAt

end Continuum.FiniteHeight.Raised
end
