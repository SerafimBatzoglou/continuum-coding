import Continuum.ArrayForcing

/-! # Recovering the simultaneous rows from a set satisfying the array sentence -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.A.ArrayName.Full
open Cardinal Set Value SmallName SmallName.Coordinates BooleanTest.Eval
open BooleanTest.Game (pick_at)
open BooleanTest.Truth (join)
open BooleanTest.Full (vertices colors)

variable {B : Set Mu} {P : Type} [Preorder P] {p q : P}

variable {z : ArrayName B Unit} {S : Set ℕ}

def widen (S : Set ℕ) (f : Kappa → S → VertexSet B → Value Unit) : Rows B Unit := by
  classical
  exact fun i k v => if h : k ∈ S then f i ⟨k,h⟩ v else ⊥

theorem widen_at (f : Kappa → S → VertexSet B → Value Unit) (i : Kappa)
    (k : S) (v : VertexSet B) : widen S f i k.val v = f i k v := by
  simp only [widen,dite_eq_left k.property]

theorem at_unit (F : Unit → Prop) : (∀ x, F x) ↔ F () := ⟨fun h => h (),fun h _ => h⟩

theorem read_set (h : (richSet z).atCond ()) : z.Rich := by
  rw [richSet_eq,inf_at] at h
  obtain ⟨a,all⟩ := h
  simp only [array,all_at,inf_at,imp_at,and_imp,join] at a
  refine ⟨fun v δ => top_unique (fun _ _ => (join _).mpr (a.1 v δ)),
    fun v δ x y _ => a.2.1 v δ x y () le_rfl,?_,?_⟩
  · intro v u ne _
    exact ⟨(),le_rfl,a.2.2 v u ne⟩
  intro S f p tot inj tags w word
  cases p
  let L (k : ℕ) := Value.const Unit (k ∈ S)
  have ok : (valid L (widen S f)).atCond () := by
    simp only [valid,inf_at,all_at,imp_at,and_imp]
    refine ⟨?_,?_,?_⟩
    · intro i k _ _ hk
      simpa only [widen,dite_eq_left (show k ∈ S from hk)] using tot i ⟨k,hk⟩
    · intro i j k l v u _ _ hk hl
      simp only [widen,dite_eq_left (show k ∈ S from hk),dite_eq_left (show l ∈ S from hl)]
      simpa only [Subtype.ext_iff,Value.const] using inj () le_rfl i j ⟨k,hk⟩ ⟨l,hl⟩ v u
    · intro i j k v u _ _ hk
      simp only [widen,dite_eq_left (show k ∈ S from hk)]
      exact tags () le_rfl i j ⟨k,hk⟩ v u
  simp only [all_at,challenge,binary_eq,imp_at,inf_at,and_imp] at all
  have hitY := all L (widen S f) w () le_rfl ok word
  simp only [join] at hitY
  obtain ⟨Y,ν,t⟩ := hitY
  simp only [realizes,inf_at,injection_at,all_at,join,imp_at,at_unit,le_refl,forall_true_left] at t
  choose e d data using t.2.1
  have one (a : ℕ) (j) (r : (Y a j).atCond ()) : j = e a :=
    (t.1 a a j (e a) r (data a).1).mp rfl
  have ee : Function.Injective e := fun a b =>
    (t.1 a b (e a) (e b) (data a).1 (data b).1).mpr
  have row (a : ℕ) (k : S) : ∃ v, (f (e a) k v).atCond () ∧ (z v ν (d a)).atCond () := by
    simpa only [widen_at] using (data a).2.2 k.val k.property
  choose v hit fix using row
  refine ⟨(),le_rfl,⟨e,ee⟩,v,ν,d,hit,fun a => (data a).2.1,?_,fix⟩
  intro a b l δ lt
  obtain ⟨y,u⟩ := t.2.2 l.val l.property ⟨δ,lt⟩
  have atY (a : ℕ) : (z (v a l) δ y).atCond () := by
    obtain ⟨i,j,r,g,q⟩ := u a
    rw [one a i r,widen_at] at g
    have eq := (inj () le_rfl _ _ _ _ _ _ g (hit a l)).mp ⟨rfl,rfl⟩
    exact eq ▸ q
  exact ⟨y,atY a,atY b⟩


end Continuum.A.ArrayName.Full
end
