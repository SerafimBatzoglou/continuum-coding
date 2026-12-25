import Continuum.RaisedBag
import Continuum.IdealValues

/-! # Interpreting the tagged lookup and both signs on the composite order -/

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
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

open Template Template.Boolean

variable {F : Language.Matrix (Params (n+1))}
    {B : NodeAt (n+2) → Name (Batch.height (n+1)) P}
    {a : Fin (n+2) → α} {b : Fin (n+1) → α} {v : α → Obj P}

theorem tag_body (s : Bool) (x bag : Obj P) (t : Fin 3 → Obj P) :
    let v := Sum.elim (add (Ideal.inputs (topSet P m) x) bag) t
    truth (tagBody F s) v = Template.Boolean.flag s (t 1) ⊓ truth (Lookup.formula F).check
      (add (Lookup.params (topSet P m) (t 0) x (t 1)) (t 2)) := by
  intro v
  have e : v ∘ add (Lookup.params (.inl (some false)) (.inr 0) (.inl (some true))
        (.inr 1)) (.inr 2) = add (Lookup.params (topSet P m) (t 0) x (t 1)) (t 2) := by
    funext i
    rcases i with _ | (_|_|_|_) <;> rfl
  rw [tagBody,Compiled.t_and,flag_eq,truth_rename,e]
  rfl

def taggedValue (F : Language.Matrix (Params m)) (s : Bool) (x : Obj P) :=
  ⨆ i : Entry m P, ⨆ d : Entry m P, ⨆ w : Entry m P,
    Template.Boolean.flag s d.val ⊓ rowValue F i.val x d.val w.val

theorem tag_lookup (basis : Batch.Basis P n 0) (s : Bool) (x : Entry (n+1) P)
    (D : Obj P → Value P) (admits : ∀ y, Packed (width (n+1)) y → D y = ⊤) :
    existsIn (Ideal.inputs (topSet P (n+1)) x.val) (Ideal.tagged F s) D =
      taggedValue F s x.val := by
  apply Value.ext
  intro p
  rw [existsIn,taggedValue,some_at,some_at]
  constructor
  · intro h q l
    obtain ⟨r,k,bag,_,g⟩ := h q l
    obtain ⟨v,u,t,a⟩ := read_vec _ (tagBody F s) g r le_rfl
    rw [tag_body (F := F) s x.val bag t] at a
    obtain ⟨o,j,i,d,w,_,e,h⟩ := lookup_sound basis a.2 v le_rfl
    exact ⟨o,j.trans (u.trans k),i,pick_at d (pick_at w
      ⟨flag_congr e (Value.down _ j a.1),h⟩)⟩
  · intro h q l
    obtain ⟨r,k,i,g⟩ := h q l
    obtain ⟨v,u,d,a⟩ := (some_at ..).mp g r le_rfl
    obtain ⟨o,j,w,hf,h⟩ := (some_at ..).mp a v le_rfl
    obtain ⟨b,hb⟩ := lookup_complete basis i x d w h
    let T : Fin 3 → Entry (n+1) P := ![i,d,b]
    let bag := family (objects T)
    have pack : Packed (width (n+1)) bag := Packed.of_family (infinite (n+1)) _
      (mk_lt_aleph0.le.trans (infinite (n+1))) (fun z => (T z).property)
    refine ⟨o,j.trans (u.trans k),bag,by rw [admits _ pack]; trivial,?_⟩
    refine give_vec (f := tagBody F s) (objects T) id rfl ?_
    rw [tag_body (F := F) s x.val bag (objects T ∘ id)]
    exact ⟨hf,hb⟩

variable {i x d w : Entry (n+1) P}

theorem Interprets.hit (h : Interprets F B)
    (g : (rowValue F i.val x.val d.val w.val).atCond q)
    (one : (singletonValue d.val).atCond q) : (internalTag (subsetRead x)).atCond q := by
  intro r k C hc
  have meet := positive (i := i) (x := x) (d := d) (w := w) (c := write C) h
    (Value.down _ k g) (Value.down _ k one) ((write_club C).mpr hc)
  have a := (hit_iff (Value.down _ k (local_set g.2.1))).mp meet
  rw [write,Coordinates.trace_write] at a
  exact a

theorem Interprets.miss (h : Interprets F B)
    (g : (rowValue F i.val x.val d.val w.val).atCond q)
    (zero : (d.val =ᴮ z P).atCond q) :
    ((internalTag (subsetRead x))ᶜ).atCond q := by
  intro r k a
  obtain ⟨s,u,y,c⟩ := negative (i := i) (x := x) (d := d) (w := w) h g zero r k
  exact c.2 s le_rfl (meets_of_stationary (Value.down _ (u.trans k) (local_set g.2.1))
    (Value.down _ u a) c.1)


theorem Interprets.tags (h : Interprets F B) (s : Bool) (x : Entry (n+1) P) :
    (taggedValue F s x.val).atCond q ↔ (x.val ⊆ᴮ topSet P (n+1) ⊓
      sign s (internalTag (subsetRead x))).atCond q := by
  constructor
  · intro t
    apply Value.regular
    intro r k
    obtain ⟨a,b,i,c⟩ := (some_at ..).mp t r k
    obtain ⟨o,u,d,e⟩ := (some_at ..).mp c a le_rfl
    obtain ⟨y,v,w,f,g⟩ := (some_at ..).mp e o le_rfl
    refine ⟨y,v.trans (u.trans b),g.2.1,?_⟩
    cases s
    · exact h.miss (i := i) (x := x) (d := d) (w := w) g f
    · exact h.hit (i := i) (x := x) (d := d) (w := w) g f
  · intro t
    apply Value.regular
    intro r k
    obtain ⟨a,b,j,d,w,g⟩ := onto_rows (x := x) h t.1 r k
    obtain ⟨o,u,f⟩ := g.2.2.1 a le_rfl
    have G := Value.down _ u g
    have oq := u.trans (b.trans k)
    have A := Value.down _ oq t.2
    refine ⟨o,u.trans b,pick_at j (pick_at d (pick_at w ⟨?_,G⟩))⟩
    cases s
    · exact f.resolve_right fun one => A o le_rfl
        (h.hit (i := j) (x := x) (d := d) (w := w) G one)
    · exact f.resolve_left fun zero =>
        h.miss (i := j) (x := x) (d := d) (w := w) G zero o le_rfl A
end Continuum.FiniteHeight.Raised
end
