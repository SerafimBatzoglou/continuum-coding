import Continuum.LookupBag

/-! # Truth of the tagged lookup with K as its sole ordinal parameter -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Iteration.Final Tower.Eval BooleanTest.Game

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {m n : ℕ}
    {F : Language.Matrix (Params m)}
open Language.Matrix (add)
variable {α : Type} {v : α → Obj P} {a : Fin (m+1) → α} {b : Fin m → α}

def flag (s : Bool) (d : Obj P) := if s then singletonValue d else d =ᴮ z P

theorem flag_eq (s : Bool) (v : α → Obj P) (j : α) :
    truth (Ideal.tag s j) v = flag s (v j) := by
  cases s
  · exact empty_truth ..
  · exact unit_truth ..

theorem flag_congr {s : Bool} {x y : Obj P} (e : (x =ᴮ y).atCond p)
    (h : (flag s x).atCond p) : (flag s y).atCond p := by
  have eq (a : Obj P) := flag_eq s (fun _ : Unit => a) ()
  rw [← eq y]
  exact truth_subst _ (v := fun _ => x) (by rw [eq]; exact h) (fun _ => e)

def tagBody (F : Language.Matrix (Params m)) (s : Bool) :=
  (Ideal.tag s (.inr 1 : Ideal.Slots)).and ((Lookup.formula F).check.rename
    (add (Lookup.params (.inl (some false)) (.inr 0) (.inl (some true)) (.inr 1)) (.inr 2)))

theorem tag_body (s : Bool) (x bag : Obj P) (t : Fin 3 → Obj P) :
    let v := Sum.elim (add (Ideal.inputs (topSet P m) x) bag) t
    truth (tagBody F s) v = flag s (t 1) ⊓ truth (Lookup.formula F).check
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
    flag s d.val ⊓ rowValue F i.val x d.val w.val

theorem tag_value (lev : FiniteLevels P) (cap : Collects (base m) P) (s : Bool) (x : Entry m P)
    (D : Obj P → Value P) (admits : ∀ y, Packed (base m) y → D y = ⊤) :
    existsIn (Ideal.inputs (topSet P m) x.val) (Ideal.tagged F s) D =
      taggedValue F s x.val := by
  apply Value.ext
  intro p
  rw [existsIn,taggedValue,some_at,some_at]
  constructor
  · intro h q l
    obtain ⟨r,k,bag,_,g⟩ := h q l
    obtain ⟨v,u,t,a⟩ := read_vec _ (tagBody F s) g r le_rfl
    rw [tag_body (F := F) s x.val bag t] at a
    obtain ⟨o,j,i,d,w,_,e,h⟩ := lookup_sound lev cap a.2 v le_rfl
    exact ⟨o,j.trans (u.trans k),i,pick_at d (pick_at w
      ⟨flag_congr e (Value.down _ j a.1),h⟩)⟩
  · intro h q l
    obtain ⟨r,k,i,g⟩ := h q l
    obtain ⟨v,u,d,a⟩ := (some_at ..).mp g r le_rfl
    obtain ⟨o,j,w,hf,h⟩ := (some_at ..).mp a v le_rfl
    obtain ⟨b,hb⟩ := lookup_complete cap i x d w h
    let T : Fin 3 → Entry m P := ![i,d,b]
    let bag := family (objects T)
    have pack : Packed (base m) bag := Packed.of_family (aleph0_le_aleph _) _
      (mk_lt_aleph0.le.trans (aleph0_le_aleph _)) (fun z => (T z).property)
    refine ⟨o,j.trans (u.trans k),bag,by rw [admits _ pack]; trivial,?_⟩
    refine give_vec (f := tagBody F s) (objects T) id rfl ?_
    rw [tag_body (F := F) s x.val bag (objects T ∘ id)]
    exact ⟨hf,hb⟩

end Continuum.FiniteHeight.Template.Boolean
end
