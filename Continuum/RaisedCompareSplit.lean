import Continuum.RaisedSegmentValues

/-! # Comparing arbitrary names by a certified separating segment -/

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

open Language.Matrix (add)
open Iteration.Final
variable {F : Language.Matrix (Params m)}

variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}
variable {H : Obj P → Value P}

def comparison (m : ℕ) (φ : Existential FiniteHeight.Entry) (H : Obj P → Value P) (x y : Obj P) :=
  existsIn (entry (topSet P m) x y) φ H

def splitBody (φ : Existential FiniteHeight.Entry) : Language.Matrix Catalog.CompSlots :=
  let cert := (Prefix.formula φ).check.rename (add (Ideal.inputs (.inl (some .k)) (.inr 0)) (.inr 1))
  cert.and ((Language.Matrix.mem (.inl (some .b)) (.inr 0)).and
    (Language.Matrix.mem (.inl (some .x)) (.inr 0)).neg)

theorem split_body (m : ℕ) (x y bag : Obj P) (t : Fin 2 → Obj P) :
    let v := Sum.elim (add (entry (topSet P m) x y) bag) t
    truth (splitBody φ) v =
      prefixCheck m φ (t 0) (t 1) ⊓ (x ∈ᴮ t 0 ⊓ (y ∈ᴮ t 0)ᶜ) := by
  intro v
  have e : v ∘ add (Ideal.inputs (.inl (some .k)) (.inr 0)) (.inr 1) =
      add (Ideal.inputs (topSet P m) (t 0)) (t 1) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  rw [splitBody,Compiled.t_and,truth_rename,e,Compiled.t_and,Compiled.t_mem,
    Compiled.t_neg,Compiled.t_mem]
  rfl

theorem give_split (inc : ∀ x, Packed (width m) x → H x = ⊤) (a w : Entry m P)
    (h : (prefixCheck m φ a.val w.val).atCond p)
    (u : (x ∈ᴮ a.val).atCond p) (v : (y ∈ᴮ a.val)ᶜ.atCond p) :
    (comparison m (Catalog.splitTest φ) H x y).atCond p := by
  let t : Fin 2 → Entry m P := ![a,w]
  let b := family (objects t)
  have small : Packed (width m) b := Packed.of_family (infinite m) _
    (mk_lt_aleph0.le.trans (infinite m)) (fun j => (t j).property)
  apply pick_at b
  refine ⟨by rw [inc _ small]; trivial,?_⟩
  refine give_vec (f := splitBody φ) (objects t) id rfl ?_
  rw [split_body (φ := φ) m x y b (objects t ∘ id)]
  exact ⟨h,u,v⟩

theorem ListAt.compare_split (a : ListAt p D G) (c : Certified p G φ) (lev : Batch.AdjustedLevels P m)
    (cap : CollectsAt (width m) P) (inc : ∀ x, Packed (width m) x → H x = ⊤)
    (l : q ≤ p) (dy : (D y).atCond q) :
    (comparison m (Catalog.splitTest φ) H x y).atCond q ↔ (earlier G x y).atCond q := by
  constructor
  · intro h
    apply Value.regular
    intro r d
    obtain ⟨s,k,b,_,u⟩ := (some_at ..).mp h r d
    obtain ⟨v,f,t,g⟩ := read_vec _ (splitBody φ) u s le_rfl
    rw [split_body (φ := φ) m x y b t] at g
    have vq := f.trans (k.trans d)
    obtain ⟨w,e,i,j⟩ := a.prefix_sound c lev (vq.trans l) g.1 v le_rfl
    obtain ⟨z,o,n,m⟩ := (some_at ..).mp (a.first_total l dy) w (e.trans vq)
    have big : i ≤ n := le_of_not_gt fun lt => g.2.2 z (o.trans e)
      ((j y z o).mpr ((initial_iff m).mpr lt))
    have left := (j x z o).mp (Value.down _ (o.trans e) g.2.1)
    obtain ⟨z',b',j',lt,n'⟩ := initial_at.mp left z le_rfl
    exact ⟨z',b'.trans (o.trans (e.trans (f.trans k))),pick_at n
      ⟨pick_at (⟨j',lt.trans_le big⟩ : Set.Iio n) n',Value.down _ b' m⟩⟩
  · intro h
    apply Value.regular
    intro r d
    obtain ⟨s,k,i,u,f⟩ := (some_at ..).mp h r d
    obtain ⟨v,b,A,w,e,t⟩ := a.prefix_complete c lev cap i s (k.trans (d.trans l))
    refine ⟨v,b.trans k,give_split inc A w t ((e x v le_rfl).mpr (Value.down _ b u)) ?_⟩
    exact fun z o m => f.2 z (o.trans b) ((e y z o).mp m)

end Continuum.FiniteHeight.Raised
end
