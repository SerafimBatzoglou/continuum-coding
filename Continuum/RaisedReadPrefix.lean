import Continuum.RaisedPrefixValues

/-! # Reading an arbitrary bag that claims to certify a proper prefix -/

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

def RangeAt (G : NodeAt (m+1) → Obj P → Value P) (A : Obj P) (i : NodeAt (m+1)) (q : P) :=
  ∀ x, Same q (x ∈ᴮ A) (ListAt.initial G i x)

theorem RangeAt.down (a : RangeAt G A i q) (l : r ≤ q) : RangeAt G A i r :=
  fun x _ k => a x _ (k.trans l)

theorem RangeAt.eq {B : Obj P} (a : RangeAt G A i q) (b : RangeAt G B i q) :
    (A =ᴮ B).atCond q := by
  apply (Internal.eq_iff ..).mpr
  exact fun x r l => (a x r l).trans (b x r l).symm

theorem Certified.rowIn_sound (c : Certified p G φ) (l : q ≤ p)
    (e : (b =ᴮ (atOrd P m i).val).atCond q)
    (h : (rowIn m φ bag b x).atCond q) : (G i x).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,w,_,t⟩ := (some_at ..).mp h r d
  have u := k.trans d
  exact ⟨s,k,c.sound _ _ w s (u.trans l) (check_congr (Value.down _ u e) (eq_refl _ _) t)⟩

theorem ListAt.range_of_both (a : ListAt p D G) (c : Certified p G φ) (l : q ≤ p)
    (e : (b =ᴮ (atOrd P m i).val).atCond q)
    (h : (bothWays m φ A b bag).atCond q) : RangeAt G A i q := by
  intro x r d
  constructor
  · intro hit
    apply initial_at.mpr
    intro s k
    have v := (imp_at ..).mp ((all_at ..).mp h.2 x) r d hit
    obtain ⟨t,o,j,u,w⟩ := (some_at ..).mp v s k
    have tq := o.trans (k.trans d)
    obtain ⟨b',r',j',lt,g⟩ := in_prefix (mem_subst (eq_refl _ _) (Value.down _ tq e) u) t le_rfl
    exact ⟨b',r'.trans o,j',lt,c.rowIn_sound (r'.trans (tq.trans l)) g (Value.down _ r' w)⟩
  · intro hit
    apply Value.regular
    intro s k
    obtain ⟨t,o,j,lt,g⟩ := initial_at.mp hit s k
    let J := (atOrd P m j).val
    have tq := o.trans (k.trans d)
    have jb := mem_subst (eq_refl J t) (eq_flip (Value.down _ tq e)) (prefix_mem lt t)
    have v := (imp_at ..).mp ((all_at ..).mp h.1 J) t tq jb
    obtain ⟨u,f,y,b,w⟩ := (some_at ..).mp v t le_rfl
    have up := f.trans (tq.trans l)
    have eq := a.single j _ _ u up (Value.down _ f g) (c.rowIn_sound up (eq_refl _ _) w)
    exact ⟨u,f.trans o,mem_subst (eq_flip eq) (eq_refl _ _) b⟩

theorem ListAt.prefix_sound (a : ListAt p D G) (c : Certified p G φ) (lev : Batch.AdjustedLevels P m)
    (l : q ≤ p) (h : (prefixCheck m φ A bag).atCond q) :
    dense q fun r => ∃ i, RangeAt G A i r := by
  rw [prefix_value] at h
  intro r d
  obtain ⟨s,k,b,_,t⟩ := (some_at ..).mp h r d
  obtain ⟨v,u,_,_,ord,sz,both⟩ := (some_at ..).mp t s le_rfl
  obtain ⟨i,w,z,e⟩ := prefix_index lev ord sz
  have wr := z.trans (u.trans k)
  exact ⟨w,wr,i,a.range_of_both c (wr.trans (d.trans l)) e (Value.down _ z both)⟩

end Continuum.FiniteHeight.Raised
end
