import Continuum.RaisedOperations

/-! # Ground bijections between arbitrary coordinate families -/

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

open SmallName.Compiled (graph bijective single_inverse bij_value points_eq Maps agree_at compare_images)
variable {I J : Type} {A : Coordinates P I} {B : Coordinates P J}

theorem all_family (g : I → Obj P) {v : α → Obj P} (b : α)
    (f : Language.Matrix (Option α)) (h : v b = family g) :
    truth (.all b f) v = ⨅ i, truth f (add v (g i)) :=
  truth_all_family v b f g h

theorem ex_family (g : I → Obj P) {v : α → Obj P} (b : α)
    (f : Language.Matrix (Option α)) (h : v b = family g) :
    truth (Language.Matrix.ex b f) v = ⨆ i, truth f (add v (g i)) :=
  truth_ex b f v g h

open SmallName.Compiled (tripleCtx) in
theorem family_bij (A : Coordinates P I) (B : Coordinates P J) (f : Obj P) :
    bij (family A.point) (family B.point) f = bijective (graph A B f) := by
  let L : tripleCtx.Ref Prod.fst := ⟨some false,fun _ => rfl⟩
  let R : tripleCtx.Ref (fun z => z.2.1) := ⟨some true,fun _ => rfl⟩
  let F : tripleCtx.Ref (fun z => z.2.2) := ⟨none,fun _ => rfl⟩
  let v : tripleCtx.Slot → Obj P := fun z => z.elim f (fun t => if t then family B.point else family A.point)
  change bij (v L.slot) (v R.slot) (v F.slot) = _
  rw [← bij_value L R F v,bijective,← single_inverse]
  simp only [Language.Context.Ref.bij,Language.Context.Bounded.and,Language.Context.Ref.ball,Language.Context.Ref.bex,
    Language.Context.Ref.link,Language.Context.Ref.eq,Language.Context.Bounded.imp,Language.Context.Ref.up,Language.Context.last]
  have vl : v L.slot = family A.point := rfl
  have vr : v R.slot = family B.point := rfl
  simp (disch := simp only [Language.Matrix.add_some,vl,vr]) only [all_family A.point,all_family B.point,
    ex_family A.point,ex_family B.point,t_and,truth_link,truth_imp,t_eq,
    Language.Matrix.add_none,Language.Matrix.add_some,points_eq]
  rfl

def relation (A : Coordinates P I) (B : Coordinates P J) (e : I ≃ J) :=
  family (fun i => bSet.pair (A.point i) (B.point (e i)))

theorem relation_iff (e : I ≃ J) (i : I) (j : J) :
    (graph A B (relation A B e) i j).atCond p ↔ e i = j := by
  constructor
  · intro h
    obtain ⟨r,l,z,t⟩ := (family_mem ..).mp h p le_rfl
    obtain ⟨u,v⟩ := SmallName.pair_eq t
    exact (congrArg e (A.apart u)).trans (B.apart v).symm
  rintro rfl
  exact family_entry (fun i => bSet.pair (A.point i) (B.point (e i))) i p

theorem relation_bij (A : Coordinates P I) (B : Coordinates P J) (e : I ≃ J) (p : P) :
    (bij (family A.point) (family B.point) (relation A B e)).atCond p := by
  rw [family_bij]
  refine ⟨(all_at ..).mpr fun i => pick_at (e i) ((relation_iff ..).mpr rfl),
    (all_at ..).mpr fun j => pick_at (e.symm j) ((relation_iff ..).mpr (e.apply_symm_apply j)),
    (BooleanTest.Eval.injection_at _).mpr ?_⟩
  intro i j a b q _ h k
  rw [← (relation_iff ..).mp h,← (relation_iff ..).mp k,e.injective.eq_iff]

theorem rel_subst {R : BRel m} {r : Binary P} (rd : Reads R r)
    {x y x' y' : Obj P} (e : (x =ᴮ x').atCond p) (f : (y =ᴮ y').atCond p)
    (h : (r x y).atCond p) : (r x' y').atCond p := by
  let v : (Values.bothCtx m).Slot → Obj P := fun i => if i then y else x
  let w : (Values.bothCtx m).Slot → Obj P := fun i => if i then y' else x'
  have a := rd Values.lhs Values.rhs v
  have b := rd Values.lhs Values.rhs w
  change (r (v Values.lhs.slot) (v Values.rhs.slot)).atCond p at h
  change (r (w Values.lhs.slot) (w Values.rhs.slot)).atCond p
  rw [← a] at h
  rw [← b]
  apply truth_subst _ h
  rintro (_|_)
  · exact e
  · exact f



open Ordinal

theorem family_order_type {R : BRel m} {r : Binary P} (rd : Reads R r)
    (A : Coordinates P I) (rel : I → I → Prop) [IsWellOrder I rel]
    (small : ∀ i, Packed (width m) (A.point i))
    (cmp : ∀ i j p, (r (A.point i) (A.point j)).atCond p ↔ rel i j)
    {o : Ordinal.{0}} (sz : o.card ≤ width m) (t : type rel = o) (p : P) :
    (orderType m r (family A.point) (ground P o)).atCond p := by
  have iso : Nonempty (rel ≃r (LT.lt : o.ToType → _ → Prop)) := by
    rw [← type_eq]
    change type rel = typeLT o.ToType
    rw [type_toType,t]
  obtain ⟨e⟩ := iso
  let B := Coordinates.ord P o
  let F := relation A B e.toEquiv
  have ib : #I ≤ width m := (mk_congr e.toEquiv).le.trans ((mk_toType o).le.trans sz)
  have packed (j : o.ToType) : Packed (width m) (B.point j) :=
    Packed.ground_packed (infinite m) _ ((card_le_card j.toOrd.property.le).trans sz)
  have f : Packed (width m) F := Packed.of_family (infinite m) _ ib
    fun i => Packed.pair (infinite m) (small i) (packed (e i))
  refine ⟨(Internal.ordinal_iff ..).mpr (ground_ord _ _),
    pick_at (⟨F,f⟩ : Candidates (width m) P) ?_⟩
  rw [ground_eq]
  have b := relation_bij A B e.toEquiv p
  refine ⟨b,?_⟩
  change (⨅ x : Obj P, x ∈ᴮ family A.point ⟹ ⨅ y : Obj P, y ∈ᴮ family A.point ⟹
    agree (r x y) (imageLt (family B.point) F x y)).atCond p
  simp only [all_at,imp,imp_at]
  intro x q l hx y u k hy
  have maps (z : Obj P) (i : I) (a : P) (h : (z =ᴮ A.point i).atCond a) :
      Maps (family A.point) (family B.point) F z (B.point (e i)) a := by
    refine ⟨mem_subst (eq_flip h) (eq_refl _ _) (family_entry _ i a),
      family_entry _ _ a,?_⟩
    exact mem_subst (pair_of_eq (eq_flip h) (eq_refl _ _)) (eq_refl _ _)
      ((relation_iff (A := A) (B := B) e.toEquiv i (e i)).mpr rfl)
  apply Value.regular
  intro v d
  obtain ⟨a,g,i,hi⟩ := (family_mem ..).mp hx v (d.trans k)
  obtain ⟨z,j,w,hw⟩ := (family_mem ..).mp hy a (g.trans d)
  refine ⟨z,j.trans g,(agree_at ..).mpr ?_⟩
  intro t c
  have ex := Value.down _ (c.trans j) hi
  have ey := Value.down _ c hw
  have lt : (B.point (e i) ∈ᴮ B.point (e w)).atCond t ↔ rel i w :=
    (iff_of_eq (congrArg (fun x : Value P => x.atCond t)
      (SmallName.Compiled.slot_mem (P := P) (e i) (e w)))).trans e.map_rel_iff
  exact (show (r x y).atCond t ↔ (r (A.point i) (A.point w)).atCond t from
    ⟨rel_subst rd ex ey,rel_subst rd (eq_flip ex) (eq_flip ey)⟩).trans
    ((cmp i w t).trans ((compare_images b (c.trans (j.trans (g.trans (d.trans (k.trans l)))))
      (maps x i t ex) (maps y w t ey)).trans lt).symm)

end Continuum.FiniteHeight.Raised
end
