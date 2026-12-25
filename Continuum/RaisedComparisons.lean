import Continuum.RaisedBijection

/-! # Comparing names for nested tuples by coordinate projections -/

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

variable {R S : BRel m} {r : Binary P} {I J : Type}
open SmallName.Compiled (const_and const_neg)

theorem project_pair (h : Reads R r) (k : Bool) (x y z : Obj P) :
    project k r (bSet.pair x y) z = r (if k then y else x) z := by
  apply Value.ext
  intro p
  constructor
  · intro a
    apply Value.regular
    intro q l
    obtain ⟨u,d,_,_,b⟩ := (some_at ..).mp a q l
    obtain ⟨v,e,i,_,c⟩ := (some_at ..).mp b u le_rfl
    obtain ⟨w,f,_,_,g⟩ := (some_at ..).mp c v le_rfl
    obtain ⟨s,j,t,_,m,n⟩ := (some_at ..).mp g w le_rfl
    refine ⟨s,j.trans (f.trans (e.trans d)),rel_subst h ?_ (eq_refl _ _) n⟩
    have pr := SmallName.pair_eq m
    cases k
    · exact eq_flip pr.1
    · exact eq_flip pr.2
  · intro a
    have b : (({x,y} : Obj P) ∈ᴮ bSet.pair x y).atCond p := (mem_duo (P := P) {x} {x,y} p).2
    have c : (x ∈ᴮ ({x,y} : Obj P)).atCond p := (mem_duo x y p).1
    have d : (y ∈ᴮ ({x,y} : Obj P)).atCond p := (mem_duo x y p).2
    exact pick_at {x,y} ⟨b,pick_at x ⟨c,pick_at {x,y} ⟨b,pick_at y ⟨d,eq_refl _ _,a⟩⟩⟩⟩

omit [Nonempty P] in
theorem const_or (a b : Prop) : Value.const P a ⊔ Value.const P b = Value.const P (a ∨ b) := by
  apply Value.ext
  intro p
  constructor
  · intro h
    obtain ⟨_,_,r⟩ := h p le_rfl
    exact r
  · intro h q _
    exact ⟨q,le_rfl,h⟩

structure Reading (P : Type) [Preorder P] [Nonempty P] (R : BRel m) where
  val : Binary P
  reads : Reads R val

namespace Reading

def lt : Reading P (BRel.lt (height := m)) := ⟨_,Reads.lt⟩
def eq : Reading P (BRel.eq (height := m)) := ⟨_,Reads.eq⟩
def neg (f : Reading P R) : Reading P R.neg := ⟨_,f.reads.neg⟩
def flip (f : Reading P R) : Reading P R.flip := ⟨_,f.reads.flip⟩
def left (f : Reading P R) : Reading P R.left := ⟨_,f.reads.proj false⟩
def right (f : Reading P R) : Reading P R.right := ⟨_,f.reads.proj true⟩
def fst (f : Reading P R) : Reading P R.fst := f.flip.left.flip
def snd (f : Reading P R) : Reading P R.snd := f.flip.right.flip
def and (f : Reading P R) (g : Reading P S) : Reading P (R.and S) := ⟨_,f.reads.and g.reads⟩
def or (f : Reading P R) (g : Reading P S) : Reading P (R.or S) := ⟨_,f.reads.or g.reads⟩
def lex (f : Reading P R) (g : Reading P S) : Reading P (R.lex S) :=
  f.left.fst.or (eq.left.fst.and g.right.snd)

variable (f : Reading P R) (g : Reading P S) (x y z : Obj P)

theorem left_val : f.left.val (bSet.pair x y) z = f.val x z :=
  project_pair f.reads false x y z
theorem right_val : f.right.val (bSet.pair x y) z = f.val y z :=
  project_pair f.reads true x y z
theorem fst_val : f.fst.val z (bSet.pair x y) = f.val z x := f.flip.left_val x y z
theorem snd_val : f.snd.val z (bSet.pair x y) = f.val z y := f.flip.right_val x y z
theorem and_val : (f.and g).val x y = f.val x y ⊓ g.val x y := rfl
theorem or_val : (f.or g).val x y = f.val x y ⊔ g.val x y := rfl
theorem lex_val (w : Obj P) :
    (f.lex g).val (bSet.pair x y) (bSet.pair z w) = f.val x z ⊔ (x =ᴮ z ⊓ g.val y w) := by
  simp only [lex,or_val,and_val,fst_val,snd_val,left_val,right_val]
  rfl

end Reading

end Continuum.FiniteHeight.Raised
end
