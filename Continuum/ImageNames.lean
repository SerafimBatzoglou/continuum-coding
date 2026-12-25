import Continuum.Lexical

/-! # Comparing names for the ordinal images of an ordered set -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}
namespace Compiled
open Hereditary BooleanTest.Game
variable {Γ Δ : Type 1} {C : Context Γ} {D : Context Δ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}

variable {A B D' F G : Obj P} {r : Binary P}

structure Maps (A B F x y : Obj P) (p : P) : Prop where
  src : (x ∈ᴮ A).atCond p
  tgt : (y ∈ᴮ B).atCond p
  hit : (link F x y).atCond p

theorem Maps.down (m : Maps A B F x y p) (l : q ≤ p) : Maps A B F x y q :=
  ⟨Value.down _ l m.src,Value.down _ l m.tgt,Value.down _ l m.hit⟩

theorem Maps.replace {z : Obj P} (m : Maps A B F x y p) (e : (y =ᴮ z).atCond p) :
    Maps A B F x z p :=
  ⟨m.src,mem_subst e (eq_refl _ _) m.tgt,mem_subst (pair_of_eq (eq_refl _ _) e) (eq_refl _ _) m.hit⟩

theorem onto (h : (bij A B F).atCond p) (l : q ≤ p) (m : (y ∈ᴮ B).atCond q) :
    ∃ s ≤ q, ∃ x, Maps A B F x y s := by
  have a := (imp_at ..).mp ((all_at ..).mp h.2.1 y) q l m
  obtain ⟨s,d,x,g,b⟩ := (some_at ..).mp a q le_rfl
  exact ⟨s,d,x,g,Value.down _ d m,b⟩

theorem from_source (h : (bij A B F).atCond p) (l : q ≤ p) (m : (x ∈ᴮ A).atCond q) :
    ∃ s ≤ q, ∃ y, Maps A B F x y s := by
  have a := (imp_at ..).mp ((all_at ..).mp h.1 x) q l m
  obtain ⟨s,d,y,g,b⟩ := (some_at ..).mp a q le_rfl
  exact ⟨s,d,y,Value.down _ d m,g,b⟩

theorem single (h : (bij A B F).atCond p) {z : Obj P}
    (l : q ≤ p) (a : Maps A B F x y q) (b : Maps A B F x z q) : (y =ᴮ z).atCond q := by
  have u := h.2.2.1
  simp only [all_at,imp,imp_at] at u
  exact u x q l a.src y q le_rfl a.tgt z q le_rfl b.tgt q le_rfl a.hit q le_rfl b.hit

theorem compare_images (h : (bij A B F).atCond p) {u w : Obj P}
    (l : q ≤ p) (a : Maps A B F x u q) (b : Maps A B F y w q) :
    (imageLt B F x y).atCond q ↔ (u ∈ᴮ w).atCond q := by
  constructor
  · intro m
    apply Value.regular
    intro s k
    obtain ⟨v,d,i,g,t⟩ := (some_at ..).mp m s k
    obtain ⟨z,j,o,e,m₁,m₂,w'⟩ := (some_at ..).mp t v le_rfl
    have zq := j.trans (d.trans k)
    have zp := zq.trans l
    have e₁ := single h zp ⟨(a.down zq).src,Value.down _ j g,m₁⟩ (a.down zq)
    have e₂ := single h zp ⟨(b.down zq).src,e,m₂⟩ (b.down zq)
    exact ⟨z,j.trans d,mem_subst e₁ e₂ w'⟩
  · intro m
    exact pick_at u ⟨a.tgt,pick_at w ⟨b.tgt,a.hit,b.hit,m⟩⟩

theorem image_iff (h : (isoGraph r A B F).atCond p) {u w : Obj P}
    (l : q ≤ p) (a : Maps A B F x u q) (b : Maps A B F y w q) :
    (u ∈ᴮ w).atCond q ↔ (r x y).atCond q := by
  have m := (imp_at ..).mp ((all_at ..).mp h.2 x) q l a.src
  have e := (imp_at ..).mp ((all_at ..).mp m y) q le_rfl b.src
  rw [← compare_images h.1 l a b]
  exact ⟨(imp_at ..).mp e.2 q le_rfl,(imp_at ..).mp e.1 q le_rfl⟩

theorem rigid_images (f : (isoGraph r A B F).atCond p) (g : (isoGraph r A D' G).atCond p)
    (b : TransitiveAt B p) (d : TransitiveAt D' p)
    {u w : Obj P} (l : q ≤ p) (a : Maps A B F x u q) (a' : Maps A D' G x w q) :
    (u =ᴮ w).atCond q := by
  induction u generalizing q x w with
  | mk I t c ih =>
    let u := bSet.mk I t c
    have lower {s : P} (k : s ≤ q) {y i j : Obj P} (e : Maps A B F y i s)
        (e' : Maps A D' G y j s) (m : (i ∈ᴮ u).atCond s) : (i =ᴮ j).atCond s := by
      apply Value.regular
      intro v z
      obtain ⟨r,h,n,_,eq⟩ := (raw_member ..).mp m v z
      have rs := h.trans z
      exact ⟨r,h,eq_trans eq (ih n (rs.trans (k.trans l))
        ((e.down rs).replace eq) (e'.down rs))⟩
    apply (Internal.eq_iff ..).mpr
    intro i s k
    have sp := k.trans l
    constructor
    · intro m
      apply Value.regular
      intro v z
      have vp := z.trans sp
      obtain ⟨r,h,y,e⟩ := onto f.1 vp (b _ _ _ vp (a.down (z.trans k)).tgt (Value.down _ z m))
      obtain ⟨n,t,j,e'⟩ := from_source g.1 (h.trans vp) e.src
      have ns := t.trans (h.trans z)
      have nq := ns.trans k
      have np := nq.trans l
      have eq := lower nq (e.down t) e' (Value.down _ ns m)
      have rel := (image_iff f np (e.down t) (a.down nq)).mp (Value.down _ ns m)
      exact ⟨n,t.trans h,mem_subst (eq_flip eq) (eq_refl _ _)
        ((image_iff g np e' (a'.down nq)).mpr rel)⟩
    · intro m
      apply Value.regular
      intro v z
      have vp := z.trans sp
      obtain ⟨r,h,y,e'⟩ := onto g.1 vp (d _ _ _ vp (a'.down (z.trans k)).tgt (Value.down _ z m))
      obtain ⟨n,t,j,e⟩ := from_source f.1 (h.trans vp) e'.src
      have ns := t.trans (h.trans z)
      have nq := ns.trans k
      have np := nq.trans l
      have rel := (image_iff g np (e'.down t) (a'.down nq)).mp (Value.down _ ns m)
      have mem := (image_iff f np e (a.down nq)).mpr rel
      exact ⟨n,t.trans h,mem_subst (lower nq e (e'.down t) mem) (eq_refl _ _) mem⟩

theorem type_inclusion (f : (orderType r A B).atCond p) (g : (orderType r A D').atCond p)
    (l : q ≤ p) (m : (x ∈ᴮ B).atCond q) : (x ∈ᴮ D').atCond q := by
  have b := ((Internal.ordinal_iff ..).mp f.1).1
  have d := ((Internal.ordinal_iff ..).mp g.1).1
  apply Value.regular
  intro v z
  obtain ⟨r,h,F,e⟩ := (some_at ..).mp f.2 v (z.trans l)
  obtain ⟨s,k,G,e'⟩ := (some_at ..).mp g.2 r (h.trans (z.trans l))
  have sq := k.trans (h.trans z)
  obtain ⟨u,i,y,a⟩ := onto e.1 k (Value.down _ sq m)
  obtain ⟨n,t,w,a'⟩ := from_source e'.1 i a.src
  have np := t.trans (i.trans (sq.trans l))
  have eq := rigid_images (Value.down _ (t.trans (i.trans k)) e) (Value.down _ (t.trans i) e')
    (fun _ _ _ j => b _ _ _ (j.trans np)) (fun _ _ _ j => d _ _ _ (j.trans np))
    le_rfl (a.down t) a'
  exact ⟨n,t.trans (i.trans (k.trans h)),mem_subst (eq_flip eq) (eq_refl _ _) a'.tgt⟩

theorem type_unique (f : (orderType r A B).atCond p) (g : (orderType r A D').atCond p) :
    (B =ᴮ D').atCond p :=
  (Internal.eq_iff ..).mpr fun _ _ l => ⟨type_inclusion f g l,type_inclusion g f l⟩

abbrev bothCtx : Context (H × H) :=
  ⟨Bool,fun z i => if i then z.2 else z.1⟩

def lhs : bothCtx.Ref Prod.fst := ⟨false,fun _ => rfl⟩
def rhs : bothCtx.Ref Prod.snd := ⟨true,fun _ => rfl⟩

theorem from_ground_type {R : BRel} (rd : Reads R r) (a b : H)
    (h : R.TypeOf a b) (p : P) : (orderType r (liftH P a) (liftH P b)).atCond p := by
  have e := cert_ground _ _ (((R.typeCheck lhs rhs).correct (a,b)).mpr h) p
  rw [type_value lhs rhs _ rd] at e
  exact e

theorem orderType_replace {R : BRel} (rd : Reads R r)
    (h : (orderType r A B).atCond p) (e : (B =ᴮ D').atCond p) :
    (orderType r A D').atCond p := by
  let v : bothCtx.Slot → Obj P := fun i => if i then B else A
  let w : bothCtx.Slot → Obj P := fun i => if i then D' else A
  change (orderType r (v lhs.slot) (v rhs.slot)).atCond p at h
  change (orderType r (w lhs.slot) (w rhs.slot)).atCond p
  rw [← type_value lhs rhs _ rd] at h ⊢
  refine cert_subst _ h ?_
  rintro (_|_)
  · exact eq_refl _ _
  · exact e

theorem Computes.typeOf {Γ : Type 1} {C : Context Γ} {a b : Γ → H}
    {s : C.Term a} {v : C.Slot → Obj P} {R : BRel} (rd : Reads R r)
    (valid : ∀ γ z, R.TypeOf (a γ) z ↔ z = b γ)
    {A B : H} (m : Computes s v (liftH P A) p) (h : R.TypeOf A B) :
    Computes (s.typeOf R valid) v (liftH P B) p := by
  refine ⟨liftH_packed _,fun z q l => ?_⟩
  simp only [Context.Term.typeOf]
  rw [((m.down l).up id z.val).use]
  simp only [Context.Code.congr]
  rw [type_value ((C.bind id).known (fun z => a z.1)) ((C.last id).keep (fun z => a z.1)) _ rd]
  have g := from_ground_type rd A B h q
  exact ⟨fun u => type_unique u g,fun e => orderType_replace rd g (eq_flip e)⟩

end Compiled

end Continuum.SmallName
end
