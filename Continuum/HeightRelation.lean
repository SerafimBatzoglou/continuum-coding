module

public import Continuum.HeightTerms

/-! # Compiling bounded comparisons of finite tuples of sets -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language
variable {height : ℕ}

structure BRel (height : ℕ) where
  rel : V height → V height → Prop
  check : ∀ {Γ : Type 1} {C : Context height Γ} {a b : Γ → V height}, C.Ref a → C.Ref b →
    C.Bounded (fun γ => rel (a γ) (b γ))

namespace BRel

def lt : BRel height := ⟨mem,fun x y => x.inside y⟩
def eq : BRel height := ⟨Eq,fun x y => x.eq y⟩
def flip (r : BRel height) : BRel height := ⟨fun x y => r.rel y x,fun x y => r.check y x⟩
def and (r s : BRel height) : BRel height :=
  ⟨fun x y => r.rel x y ∧ s.rel x y,fun x y => (r.check x y).and (s.check x y)⟩
def or (r s : BRel height) : BRel height :=
  ⟨fun x y => r.rel x y ∨ s.rel x y,fun x y => (r.check x y).or (s.check x y)⟩
def neg (r : BRel height) : BRel height := ⟨fun x y => ¬r.rel x y,fun x y => (r.check x y).neg⟩

def proj (k : Bool) (r : BRel height) : BRel height where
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

theorem proj_iff (k : Bool) (r : BRel height) (u v y : V height) :
    (proj k r).rel (pair u v) y ↔ r.rel (if k then v else u) y := by
  constructor
  · rintro ⟨_,_,x,_,_,_,z,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact h
  · intro h
    exact ⟨_,(duo_valid _ _).2.1,u,(duo_valid _ _).1,_,(duo_valid _ _).2.1,v,
      (duo_valid _ _).2.1,rfl,h⟩

def left (r : BRel height) := proj false r
def right (r : BRel height) := proj true r
def fst (r : BRel height) := (r.flip.left).flip
def snd (r : BRel height) := (r.flip.right).flip

@[simp] theorem left_pair (r : BRel height) (x y z : V height) : r.left.rel (pair x y) z ↔ r.rel x z :=
  proj_iff false r _ _ _

@[simp] theorem right_pair (r : BRel height) (x y z : V height) : r.right.rel (pair x y) z ↔ r.rel y z :=
  proj_iff true r _ _ _

@[simp] theorem fst_pair (r : BRel height) (x y z : V height) : r.fst.rel x (pair y z) ↔ r.rel x y :=
  proj_iff false r.flip _ _ _

@[simp] theorem snd_pair (r : BRel height) (x y z : V height) : r.snd.rel x (pair y z) ↔ r.rel x z :=
  proj_iff true r.flip _ _ _

def lex (r s : BRel height) := (r.left.fst).or ((eq.left.fst).and s.right.snd)

@[simp] theorem lex_pair (r s : BRel height) (x y z w : V height) :
    (lex r s).rel (pair x y) (pair z w) ↔ r.rel x z ∨ x = z ∧ s.rel y w := by
  change (_ ∨ _ ∧ _) ↔ _
  simp only [fst_pair,snd_pair,left_pair,right_pair]
  rfl

end BRel
end Continuum.FiniteHeight
