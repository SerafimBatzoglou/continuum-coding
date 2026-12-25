module

public import Continuum.PointedRank

/-! # A bounded isomorphism certificate for the pointed collapse -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Pointed
open Cardinal Language Template
variable {m : ℕ} {Γ : Type 1} {C : Context m Γ}
variable {a b d : Γ → V m}

def Valid (r x : V m) :=
  ∃ z f : V m, Checks.Trans mem z ∧ Checks.Bij f (top m) z ∧ mem x z ∧
    Checks.Link mem f (point (origin m)) x ∧
    ∀ i j, Q r i j ↔ Checks.ImageLt f z (point i) (point j)

theorem valid_iff (r x : V m) : Valid r x ↔
    ∃ g, Collapse (Q r) g ∧ Function.Injective g ∧ g (origin m) = x := by
  let A := Segment.whole (le_refl (base m))
  constructor
  · rintro ⟨z,f,tr,bij,hx,link,rel⟩
    choose g hg using fun i => bij.1 _ (point_top i)
    have eq i y (hy : mem y z) (l : Checks.Link mem f (point i) y) : g i = y :=
      bij.2.2.1 _ (point_top i) _ (hg i).1 _ hy (hg i).2 l
    have inj : Function.Injective g := by
      intro i j e
      apply point_inj
      exact bij.2.2.2 _ (hg i).1 _ (point_top i) _ (point_top j) (hg i).2
        (by rw [e]; exact (hg j).2)
    refine ⟨g,?_,inj,eq _ _ hx link⟩
    intro i y
    constructor
    · intro hy
      have yz := tr _ (hg i).1 _ hy
      obtain ⟨j,hj,l⟩ := bij.2.1 _ yz
      obtain ⟨k,rfl⟩ := in_top hj
      exact ⟨k,(rel k i).mpr ⟨_,yz,_,(hg i).1,l,(hg i).2,hy⟩,eq k _ yz l⟩
    · rintro ⟨j,h,rfl⟩
      obtain ⟨u,hu,v,hv,lu,lv,uv⟩ := (rel _ _).mp h
      rwa [eq _ _ hu lu,eq _ _ hv lv]
  · rintro ⟨g,h,inj,rfl⟩
    obtain ⟨z,tr,ran⟩ := h.transitive
    let B : Segment m (Points m) := ⟨⟨g,inj,(mk_ord_toType _).le⟩,z,ran⟩
    obtain ⟨f,hf⟩ := A.graph_exists B (Equiv.refl _)
    refine ⟨z,f,fun _ hy _ hx => tr _ hy hx,(A.bij_iff B _).mpr ⟨_,hf⟩,
      B.inside (origin m),(hf (origin m) _).mpr rfl,?_⟩
    intro i j
    apply Iff.trans _ (hf.imageLt i j).symm
    change Q r i j ↔ mem (g i) (g j)
    rw [h]
    exact ⟨fun l => ⟨i,l,rfl⟩,fun ⟨k,l,e⟩ => inj e ▸ l⟩

def zero (C : Context m Γ) : C.Term (fun _ => point (origin m)) :=
  (Context.Term.zero C).congr fun _ => by
    apply Subtype.ext
    rw [origin_empty]
    change (↑(0 : ℕ) : Ordinal.{0}).toZFSet = ∅
    rw [Nat.cast_zero,Ordinal.toZFSet_zero]

def trans (z : C.Ref d) : C.Bounded (fun γ => Checks.Trans mem (d γ)) :=
  ⟨Matrix.trans z.slot,fun γ => by rw [Matrix.eval_trans,z.valid]⟩

def validCode (k : C.Ref (fun _ => top m)) (r : C.Ref a) (x : C.Ref b) :
    C.Code (fun γ => Valid (a γ) (b γ)) := by
  let D := (C.bind id).bind id
  let z := (C.last id).up id
  let f := (C.bind id).last id
  let t := (k.up id).up id
  let y := (x.up id).up id
  let l := (r.up id).up id
  let p := fun _ : (Γ × V m) × V m => point (origin m)
  let edge := (zero D).use (((f.keep p).link (D.known p) (y.keep p)).code)
  let i := (D.last point).up point
  let j := (D.bind point).last point
  let graph := (domain t).all (((domain t).up point).all
    ((((l.up point).up point).link i j).iff
    (((f.up point).up point).imageLt ((z.up point).up point) i j)))
  exact Context.any (Context.any ((trans z).code.and ((f.bij t z).code.and
    ((y.inside z).code.and (edge.and graph.code)))))

end Continuum.FiniteHeight.Pointed
end
