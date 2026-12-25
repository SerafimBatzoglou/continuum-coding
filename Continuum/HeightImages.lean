module

public import Continuum.HeightBijection

/-! # Certifying the order type of an initial image of an enumeration -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language Cardinal Ordinal Set
variable {height : ℕ}

namespace Checks
open Language.Checks

def ImageLt (f B x y : V height) : Prop :=
  ∃ u, mem u B ∧ ∃ v, mem v B ∧ Link mem f x u ∧ Link mem f y v ∧ mem u v

def Column (f B i j g : V height) : Prop :=
  Bij g i j ∧ ∀ x, mem x i → ∀ y, mem y i → (ImageLt f B x y ↔ ImageLt g j x y)

end Checks

namespace Context
universe u
variable {Γ : Type u} {C : Context height Γ} {a b d x y : Γ → V height}

def Ref.imageLt (f : C.Ref a) (B : C.Ref b) (l : C.Ref x) (r : C.Ref y) :
    C.Bounded (fun γ => Checks.ImageLt (a γ) (b γ) (x γ) (y γ)) := by
  let u := (C.last id).up id
  let v := (C.bind id).last id
  let g := (f.up id).up id
  exact B.bex ((B.up id).bex ((g.link ((l.up id).up id) u).and
    ((g.link ((r.up id).up id) v).and (u.inside v))))

def Ref.column (f : C.Ref a) (B : C.Ref b) (i : C.Ref x) (j : C.Ref y)
    (g : C.Ref d) :
    C.Bounded (fun γ => Checks.Column (a γ) (b γ) (x γ) (y γ) (d γ)) := by
  let u := (C.last id).up id
  let v := (C.bind id).last id
  let l := ((f.up id).up id).imageLt ((B.up id).up id) u v
  let r := ((g.up id).up id).imageLt ((j.up id).up id) u v
  exact (g.bij i j).and (i.ball ((i.up id).ball (l.iff r)))

end Context

theorem Segment.Graph.imageLt {X Y : Type} {A : Segment height X} {B : Segment height Y}
    {f : V height} {e : X ≃ Y} (h : A.Graph B f e) (x y : X) :
    Checks.ImageLt f B.bound (A.val x) (A.val y) ↔ mem (B.val (e x)) (B.val (e y)) := by
  constructor
  · rintro ⟨a,ha,b,hb,u,v,lt⟩
    obtain ⟨i,rfl⟩ := (B.member _).mp ha
    obtain ⟨j,rfl⟩ := (B.member _).mp hb
    rwa [(h x _).mp u,(h y _).mp v]
  · exact fun lt => ⟨_,B.inside _,_,B.inside _,(h _ _).mpr rfl,(h _ _).mpr rfl,lt⟩

end Continuum.FiniteHeight
