import Continuum.RaisedPowerOrder

/-! # Restricting certificates to a transitive cover -/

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

variable {κ μ : Cardinal.{0}} {ψ : Existential FiniteHeight.Entry}

theorem packed_vec {α : Type} {v : α → Obj P} {n : ℕ} (c : α)
    (f : Language.Matrix (α ⊕ Fin n)) (small : Packed (width m) (v c))
    (h : (truth (Language.Matrix.vec c f) v).atCond p) :
    dense p fun r => ∃ t : Fin n → Entry m P, (truth f (Sum.elim v (objects t))).atCond r := by
  induction n generalizing p α with
  | zero =>
    rw [Language.Matrix.vec,truth_rename] at h
    have e : v ∘ Sum.elim id (Fin.elim0 : Fin 0 → α) =
        Sum.elim v (objects (Fin.elim0 : Fin 0 → Entry m P)) := by
      funext j
      rcases j with i|i
      · rfl
      · exact i.elim0
    rw [e] at h
    exact fun q l => ⟨q,le_rfl,_,Value.down _ l h⟩
  | succ n ih =>
    rw [Language.Matrix.vec,truth_exists,some_at] at h
    intro q l
    obtain ⟨r,k,x,mx,g⟩ := h q l
    obtain ⟨s,u,i,_,eq⟩ := (raw_member ..).mp mx r le_rfl
    let y : Entry m P := ⟨_,small.child i⟩
    have a : (truth (Language.Matrix.vec (some c) (f.rename Language.Matrix.shiftVec))
        (add v y.val)).atCond s := by
      apply truth_subst _ (Value.down _ u g)
      rintro (_|j)
      · exact eq
      · exact eq_refl _ _
    obtain ⟨z,d,t,b⟩ := ih (v := add v y.val) (some c) _ small a s le_rfl
    rw [truth_rename] at b
    have e : Sum.elim (add v y.val) (objects t) ∘ Language.Matrix.shiftVec =
        Sum.elim v (objects (Fin.cons y t)) := by
      funext j
      rcases j with i|i
      · rfl
      · cases i using Fin.cases <;> rfl
    rw [e] at b
    exact ⟨z,d.trans (u.trans k),_,b⟩

open FiniteHeight.Entry (CoverSlots)
def coveredBody (φ : Existential FiniteHeight.Entry) : Language.Matrix CoverSlots :=
  let a : FiniteHeight.Entry → CoverSlots := fun i => .inl (some i)
  let w : CoverSlots := .inr 0
  let z : CoverSlots := .inr 1
  let f : CoverSlots := .inr 2
  (Language.Matrix.trans z).and ((Language.Matrix.inj z (a .k) f).and
    ((Language.Matrix.mem (a .b) z).and ((Language.Matrix.mem (a .x) z).and
      ((Language.Matrix.mem w z).and (φ.check.rename (add a w))))))

theorem covered_body (m : ℕ) (b x bag : Obj P) (t : Fin 3 → Obj P) :
    let v := Sum.elim (add (entry (topSet P m) b x) bag) t
    (truth (coveredBody φ) v).atCond p ↔
      TransitiveAt (t 1) p ∧ CoveredAt (Batch.height m) (t 1) (t 2) p ∧
        (b ∈ᴮ t 1).atCond p ∧ (x ∈ᴮ t 1).atCond p ∧ (t 0 ∈ᴮ t 1).atCond p ∧
        (checksRow m φ b x (t 0)).atCond p := by
  intro v
  have eq : v ∘ add (fun i => .inl (some i)) (.inr 0) =
      add (entry (topSet P m) b x) (t 0) := by
    funext i
    cases i <;> rfl
  rw [← transitive_iff,← cover_iff]
  simp only [coveredBody,Compiled.t_and,truth_trans,truth_inj,Compiled.t_mem,truth_rename,eq,inf_at]
  rfl



def rowCert (m : ℕ) (φ : Existential FiniteHeight.Entry) (b x : Obj P) :=
  cert (width m) (entry (topSet P m) b x) φ

theorem rowCert_congr {c : Obj P} (e : (b =ᴮ c).atCond p) (a : (x =ᴮ y).atCond p)
    (h : (rowCert m φ b x).atCond p) : (rowCert m φ c y).atCond p := by
  apply cert_subst _ h
  rintro (_|_|_)
  · exact eq_refl _ _
  · exact e
  · exact a

variable {n : ℕ}

theorem restrict_read (basis : Batch.Basis P n 0)
    (h : (checksRow (n+1) (FiniteHeight.Entry.restrict φ) b x bag).atCond p) :
    (x ∈ᴮ domain (width (n+1)) P ⊓ rowCert (n+1) φ b x).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,t,a⟩ := read_vec _ (coveredBody φ) h q l
  obtain ⟨tr,cv,_,mx,mw,g⟩ := (covered_body (φ := φ) (n+1) b x bag t).mp a
  obtain ⟨s,d,w,e⟩ := read_cover basis tr cv mw r le_rfl
  obtain ⟨v,u,y,i⟩ := read_cover basis tr cv mx s d
  refine ⟨v,u.trans (d.trans k),mem_subst (eq_flip i) (eq_refl _ _)
    (y.property.in_domain_at (infinite (n+1)) (basis.collect _ le_rfl) le_rfl _),pick_at w ?_⟩
  apply truth_subst _ (Value.down _ (u.trans d) g)
  rintro (_|j)
  · exact Value.down _ u e
  · exact eq_refl _ _

theorem restrict_give (basis : Batch.Basis P n 0) (b x w : Entry (n+1) P) (h : (checksRow (n+1) φ b.val x.val w.val).atCond p) :
    ∃ z : Entry (n+1) P, (checksRow (n+1) (FiniteHeight.Entry.restrict φ) b.val x.val z.val).atCond p := by
  obtain ⟨z,f,tr,cv,s⟩ := wrap_finite basis ![b,x,w] p
  let T : Fin 3 → Entry (n+1) P := ![w,z,f]
  have small : Packed (width (n+1)) (family (objects T)) := Packed.of_family (infinite (n+1)) _
    (mk_lt_aleph0.le.trans (infinite (n+1))) (fun j => (T j).property)
  refine ⟨⟨_,small⟩,give_vec (f := coveredBody φ) (objects T) id rfl ?_⟩
  apply (covered_body (φ := φ) (n+1) b.val x.val _ (objects T ∘ id)).mpr
  exact ⟨tr,cv,s 0,s 1,s 2,h⟩

end Continuum.FiniteHeight.Raised
end
