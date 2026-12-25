module

public import Continuum.Terms

/-! # Compiling bounded comparisons of finite tuples of sets -/

@[expose] public section
namespace Continuum.Language
open Hereditary

structure BRel where
  rel : H → H → Prop
  check : ∀ {Γ : Type 1} {C : Context Γ} {a b : Γ → H}, C.Ref a → C.Ref b →
    C.Bounded (fun γ => rel (a γ) (b γ))

namespace BRel

def lt : BRel := ⟨mem,fun x y => x.inside y⟩
def eq : BRel := ⟨Eq,fun x y => x.eq y⟩
def flip (r : BRel) : BRel := ⟨fun x y => r.rel y x,fun x y => r.check y x⟩
def and (r s : BRel) : BRel :=
  ⟨fun x y => r.rel x y ∧ s.rel x y,fun x y => (r.check x y).and (s.check x y)⟩
def or (r s : BRel) : BRel :=
  ⟨fun x y => r.rel x y ∨ s.rel x y,fun x y => (r.check x y).or (s.check x y)⟩
def neg (r : BRel) : BRel := ⟨fun x y => ¬r.rel x y,fun x y => (r.check x y).neg⟩

def proj (k : Bool) (r : BRel) : BRel where
  rel x y := ∃ a, mem a x ∧ ∃ u, mem u a ∧ ∃ b, mem b x ∧ ∃ v, mem v b ∧
    x = pair u v ∧ r.rel (if k then v else u) y
  check := by
    intro Γ C x y p q
    let A := C.bind id
    let U := A.bind id
    let B := U.bind id
    let a := C.last id
    let u := ((A.last id).up id).up id
    let b := U.last id
    let v := B.last id
    let z := (((p.up id).up id).up id).up id
    let w := (((q.up id).up id).up id).up id
    cases k
    · exact p.bex (a.bex (((p.up id).up id).bex (b.bex ((z.pair u v).and (r.check u w)))))
    · exact p.bex (a.bex (((p.up id).up id).bex (b.bex ((z.pair u v).and (r.check v w)))))

theorem proj_iff (k : Bool) (r : BRel) (u v y : H) :
    (proj k r).rel (pair u v) y ↔ r.rel (if k then v else u) y := by
  constructor
  · rintro ⟨_,_,x,_,_,_,z,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact h
  · intro h
    exact ⟨_,(duo_valid _ _).2.1,u,(duo_valid _ _).1,_,(duo_valid _ _).2.1,v,
      (duo_valid _ _).2.1,rfl,h⟩

def left (r : BRel) := proj false r
def right (r : BRel) := proj true r
def fst (r : BRel) := (r.flip.left).flip
def snd (r : BRel) := (r.flip.right).flip

@[simp] theorem left_pair (r : BRel) (x y z : H) : r.left.rel (pair x y) z ↔ r.rel x z :=
  proj_iff false r _ _ _

@[simp] theorem right_pair (r : BRel) (x y z : H) : r.right.rel (pair x y) z ↔ r.rel y z :=
  proj_iff true r _ _ _

@[simp] theorem fst_pair (r : BRel) (x y z : H) : r.fst.rel x (pair y z) ↔ r.rel x y :=
  proj_iff false r.flip _ _ _

@[simp] theorem snd_pair (r : BRel) (x y z : H) : r.snd.rel x (pair y z) ↔ r.rel x z :=
  proj_iff true r.flip _ _ _

def lex (r s : BRel) := (r.left.fst).or ((eq.left.fst).and s.right.snd)

@[simp] theorem lex_pair (r s : BRel) (x y z w : H) :
    (lex r s).rel (pair x y) (pair z w) ↔ r.rel x z ∨ x = z ∧ s.rel y w := by
  change (_ ∨ _ ∧ _) ↔ _
  simp only [fst_pair,snd_pair,left_pair,right_pair]
  rfl

end BRel
end Continuum.Language
