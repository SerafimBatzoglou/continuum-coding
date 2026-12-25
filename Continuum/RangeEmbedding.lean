import Continuum.CollapseBackground

/-! # Injecting the range of a small family into the indexing ordinal -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)
open Pointed (origin pairs)
open Template.Boolean (rowCert powerDomain topSet smallDomain)
variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}

variable {f : Obj P} {g h : Points m → Obj P} {i j : Points m}

variable {J : Type} (Y : J → Obj P) (e : J ↪ Points m)

def firstMatch (j : J) (i : Points m) : Value P :=
  (⨆ k : {k // e k = i}, Y j =ᴮ Y k.val) ⊓
    ⨅ k : {k // e k < i}, (Y j =ᴮ Y k.val)ᶜ

theorem first_total (j : J) (p : P) : (⨆ i, firstMatch Y e j i).atCond p := by
  apply (some_at ..).mpr
  intro q _
  let S := {i | ∃ k, e k = i ∧ ∃ r ≤ q, (Y j =ᴮ Y k).atCond r}
  obtain ⟨i,⟨k,ek,r,d,h⟩,least⟩ :=
    wellFounded_lt.has_min S ⟨e j,j,rfl,q,le_rfl,eq_refl _ _⟩
  refine ⟨r,d,i,pick_at (⟨k,ek⟩ : {k // e k = i}) h,(all_at ..).mpr ?_⟩
  intro u v b a
  exact least (e u.val) ⟨_,rfl,_,b.trans d,a⟩ u.property

theorem first_mono {a b : J} (u : (firstMatch Y e a i).atCond p)
    (v : (firstMatch Y e b j).atCond p) (h : (Y a =ᴮ Y b).atCond p) : i ≤ j := by
  by_contra! bad
  obtain ⟨q,l,k,z⟩ := (some_at ..).mp v.1 p le_rfl
  exact (all_at ..).mp u.2 ⟨k.val,k.property.trans_lt bad⟩ q l
    (eq_trans (Value.down _ l h) z)

theorem range_embedding (p : P) : EmbedsRange p Y (firstMatch Y e) := by
  refine ⟨fun j => first_total Y e j p,?_⟩
  intro a b i j q _ u v
  refine ⟨fun h => le_antisymm (first_mono Y e u v h) (first_mono Y e v u (eq_flip h)),?_⟩
  rintro rfl
  apply Value.regular
  intro r d
  obtain ⟨s,k,x,l⟩ := (some_at ..).mp u.1 r d
  obtain ⟨t,h,y,o⟩ := (some_at ..).mp v.1 s (k.trans d)
  have eq := e.injective (x.property.trans y.property.symm)
  rw [← eq] at o
  exact ⟨t,h.trans k,eq_trans (Value.down _ h l) (eq_flip o)⟩



theorem include_range {I : Type} {F : I → Obj P} (k : I → J)
    (e : ∀ i, Y (k i) = F i) (h : (x ∈ᴮ family F).atCond p) : (x ∈ᴮ family Y).atCond p := by
  apply (family_mem ..).mpr
  intro q l
  obtain ⟨r,d,i,u⟩ := (family_mem ..).mp h q l
  exact ⟨r,d,k i,by rwa [e]⟩

theorem transitive_union {I : Type} (F : I → Obj P)
    (h : TransitiveAt (family Y) p) (c : TransitiveAt (family F) p) :
    TransitiveAt (family (Sum.elim Y F)) p := by
  intro x y q l b a
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,e⟩ := (family_mem ..).mp b r d
  have sp := k.trans (d.trans l)
  have hy := mem_subst (eq_refl _ _) e (Value.down _ (k.trans d) a)
  cases i with
  | inl i => exact ⟨s,k,include_range _ Sum.inl (fun _ => rfl) (h _ _ _ sp (family_entry Y i s) hy)⟩
  | inr i => exact ⟨s,k,include_range _ Sum.inr (fun _ => rfl) (c _ _ _ sp (family_entry F i s) hy)⟩

theorem enumerate_transitive (cb : Jech32) (p : P) (a : Packed (base m) x) :
    dense p fun q => ∃ g : Points m → Obj P, Separated q g ∧
      TransitiveAt (family g) q ∧ (x ∈ᴮ family g).atCond q := by
  obtain ⟨I,size,F,c,i,rfl⟩ := a
  let pts := fun i : Points m => pointAt P i
  let Z := Sum.elim F pts
  have sz : #(I ⊕ Points m) ≤ #(Points m) := by
    rw [mk_sum,lift_id,lift_id,mk_ord_toType]
    exact (add_le_add size le_rfl).trans_eq (add_eq_self (Tower.inf m))
  obtain ⟨j⟩ := (le_def _ _).mp sz
  have sep : Separated p pts := fun _ _ _ _ h => slot_eq h
  have inside (i : Points m) : (pts i ∈ᴮ family Z).atCond p := family_entry Z (.inr i) p
  intro q l
  obtain ⟨r,b,g,u,h⟩ := cb p Z pts (firstMatch Z j) sep inside (range_embedding Z j p) q l
  have tr : TransitiveAt (family pts) r := by
    have t : topSet P m = family pts := ground_eq ..
    rw [← t]
    exact ground_transitive _ _
  exact ⟨r,b,g,u,transfer_transitive (transitive_union F pts (closed_transitive F c r) tr)
    (eq_flip h),mem_subst (eq_refl _ _) (eq_flip h) (family_entry Z (.inl i) r)⟩

theorem rooted_presentation (cb : Jech32) (p : P) (a : Packed (base m) x) :
    dense p fun q => ∃ g : Points m → Obj P, RealizesRelation q (edges g) g ∧
      (x =ᴮ g (origin m)).atCond q := by
  classical
  intro q l
  obtain ⟨r,b,g,u,tr,h⟩ := enumerate_transitive cb p a q l
  obtain ⟨s,k,i,w⟩ := (family_mem ..).mp h r le_rfl
  let e := Equiv.swap (origin m) i
  have eq : (family g =ᴮ family (g ∘ e)).atCond s := by
    rw [Internal.eq_iff]
    intro y t _
    exact ⟨include_range _ e.symm (fun j => by simp),include_range _ e (fun _ => rfl)⟩
  exact ⟨s,k.trans b,g ∘ e,
    ⟨fun i j t d h => e.injective (u _ _ _ (d.trans k) h),
      transfer_transitive (fun _ _ _ d => tr _ _ _ (d.trans k)) eq,.refl _ _⟩,
    by simpa only [Function.comp_apply,e,Equiv.swap_apply_left] using w⟩

end Continuum.FiniteHeight.Values
end
