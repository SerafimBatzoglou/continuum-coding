import Continuum.QuotientPoints
import Continuum.RegularClosure
import Continuum.RelativeCardinals

/-! # Cardinal preservation above a chain condition in the quotient

Enumerate the potential values of each name in the intermediate model.
This is a Boolean enumeration, so the first forcing need not be closed.
-/
noncomputable section
namespace Continuum.Preparation.Batch.CardinalProof
open Cardinal Value SmallName StationaryName
variable {P R : Type} [Preorder P] [Preorder R] {κ ρ : Cardinal.{0}}

/-- Take the least label still available. -/
def first (d : Index κ → Value P) (y : Index κ) : Value P :=
  d y ⊓ ⨅ t : Set.Iio y, (d t.val)ᶜ

theorem first_unique {d : Index κ → Value P} {x y : Index κ} {p : P}
    (a : (first d x).atCond p) (b : (first d y).atCond p) : x = y := by
  rcases lt_trichotomy x y with l | e | l
  · exact ((all_at ..).mp b.2 ⟨x,l⟩ p le_rfl a.1).elim
  · exact e
  · exact ((all_at ..).mp a.2 ⟨y,l⟩ p le_rfl b.1).elim

theorem first_exists {d : Index κ → Value P} {y : Index κ} {p : P}
    (a : (d y).atCond p) : ∃ q ≤ p, ∃ x, (first d x).atCond q := by
  obtain ⟨x,⟨q,l,u⟩,m⟩ :=
    wellFounded_lt.has_min {z | ∃ s ≤ p, (d z).atCond s} ⟨y,p,le_rfl,a⟩
  exact ⟨q,l,x,u,(all_at ..).mpr fun z r b c => m z.val ⟨r,b.trans l,c⟩ z.property⟩

/-- Enumerate a Boolean subset of κ without repetition, stopping after ρ slots. -/
def row (d : Index κ → Value P) (i : Index ρ) : Index κ → Value P :=
  wellFounded_lt.fix (C := fun _ : Index ρ => Index κ → Value P)
    (fun u prev => first fun y =>
      d y ⊓ ⨅ j : Set.Iio u, (prev j.val j.property y)ᶜ) i

def left (d : Index κ → Value P) (i : Index ρ) (y : Index κ) : Value P :=
  d y ⊓ ⨅ j : Set.Iio i, (row d j.val y)ᶜ

theorem row_eq (d : Index κ → Value P) (i : Index ρ) : row d i = first (left d i) := by
  unfold row
  rw [WellFounded.fix_eq]
  rfl

theorem row_single {d : Index κ → Value P} {i : Index ρ} {x y : Index κ} {p : P}
    (a : (row d i x).atCond p) (b : (row d i y).atCond p) : x = y := by
  rw [row_eq] at a b
  exact first_unique a b

theorem row_disjoint {d : Index κ → Value P} {i j : Index ρ} {x : Index κ} {p : P}
    (a : (row d i x).atCond p) (b : (row d j x).atCond p) : i = j := by
  rcases lt_trichotomy i j with l | e | l
  · rw [row_eq] at b
    exact ((all_at ..).mp b.1.2 ⟨i,l⟩ p le_rfl a).elim
  · exact e
  · rw [row_eq] at a
    exact ((all_at ..).mp a.1.2 ⟨j,l⟩ p le_rfl b).elim

variable (π : Projection R P) (F : Index κ → R → Prop)

/-- A label is possible in the quotient when a witness has its projection
in the intermediate filter. -/
def possible (y : Index κ) : Value P :=
  close fun p => ∃ x, p ≤ π.proj x ∧ F y x

theorem possible_at {y : Index κ} {x : R} (h : F y x) :
    (possible π F y).atCond (π.proj x) :=
  fun p l => ⟨p,le_rfl,x,l,h⟩

/-- Each witness carries its position in the enumeration. -/
def flagged (i : Index ρ) (x : R) : Value P :=
  cone (π.proj x) ⊓ ⨆ y : {y // F y x}, row (possible π F) i y.val

theorem enumerate (cc : π.QuotientCC ρ)
    (unique : ∀ a b x y z, z ≤ x → z ≤ y → F a x → F b y → a = b)
    (y : Index κ) (p : P) (h : (possible π F y).atCond p) :
    (⨆ i : Index ρ, row (possible π F) i y).atCond p := by
  apply (some_at ..).mpr
  intro q l
  by_contra bad
  obtain ⟨r,m,b,lim⟩ := cc q (flagged π F) (fun _ _ _ _ e => e.1) (by
    intro t _ i j ne x w a c z zx zw _
    obtain ⟨s,d,k,u⟩ := (some_at ..).mp a.2 t le_rfl
    obtain ⟨v,g,k',u'⟩ := (some_at ..).mp c.2 s d
    have e := unique _ _ x w z zx zw k.property k'.property
    rw [← e] at u'
    exact ne (row_disjoint (Value.down _ g u) u'))
  have available : (left (possible π F) b y).atCond r := by
    refine ⟨Value.down _ (m.trans l) h, (all_at ..).mpr ?_⟩
    intro j t d e
    exact bad ⟨t,d.trans m,j.val,e⟩
  obtain ⟨s,u,k,a⟩ := first_exists available
  have atB : (row (possible π F) b k).atCond s := by rw [row_eq]; exact a
  obtain ⟨t,v,x,w,e⟩ := a.1.1 s le_rfl
  have flag : (flagged π F b x).atCond t :=
    ⟨fun _ d => ⟨_,le_rfl,d.trans w⟩,
      BooleanTest.Game.pick_at (⟨k,e⟩ : {y // F y x}) (Value.down _ v atB)⟩
  exact (lt_irrefl b) (lim t (v.trans u) b x flag)

/-- At the threshold, use the existing lifting of closure points. Above it,
the product of the old domain with the threshold is still small. -/
theorem result : Fact3Over := by
  intro ρ reg P R _ _ _ _ π _ regular cc κ le r prior
  rcases le.eq_or_lt with e|lt
  · subst κ
    exact cardinal_at (points_preserve reg (lift_points (RegularIn.closure reg regular) cc)) r
  intro ν small s sr f single onto
  let F (i : Index ν) (y : Index κ) (x : R) := x ≤ s ∧ (f i y).atCond x
  have unique (i : Index ν) : ∀ a b x y z, z ≤ x → z ≤ y → F i a x → F i b y → a = b := by
    intro a b x y z u v h k
    exact single z (u.trans h.1) i a b (Value.down _ u h.2) (Value.down _ v k.2)
  let J := Index ν × Index ρ
  have sm : #J < κ := by
    change #(Index ν × Index ρ) < κ
    simp only [mk_prod, mk_ord_toType, Cardinal.lift_id]
    exact mul_lt_of_lt (reg.unct.le.trans le) small lt
  obtain ⟨e⟩ : Nonempty (Index #J ≃ J) := Cardinal.eq.mp (mk_ord_toType _)
  let g (j : Index #J) := row (possible π (F (e j).1)) (e j).2
  apply prior #J sm (π.proj s) (π.mono sr) g
    (fun _ _ _ _ _ a b => row_single a b)
  intro y
  apply (some_at ..).mpr
  intro p l
  obtain ⟨x,d,k⟩ := π.lift s p l
  obtain ⟨w,m,i,a⟩ := (some_at ..).mp (onto y) x d
  have h := possible_at π (F i) (y := y) (x := w) ⟨m.trans d,a⟩
  obtain ⟨q,b,j,t⟩ := (some_at ..).mp
    (enumerate π (F i) cc (unique i) y (π.proj w) h) (π.proj w) le_rfl
  refine ⟨q,b.trans ((π.mono m).trans k),e.symm (i,j),?_⟩
  simp only [g,e.apply_symm_apply]
  exact t

end Continuum.Preparation.Batch.CardinalProof
end
