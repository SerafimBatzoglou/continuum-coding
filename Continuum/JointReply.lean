import Continuum.OutputMatrix

/-! # Choosing all nine replies on a common refinement -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α : Type} {p q : P} {m : ℕ}
open Iteration.Final Tower.Eval BooleanTest.Game
variable {n : ℕ} {F : Language.Matrix (Params (n+1))}
    {i x y d e w u c : Entry (n+1) P}

def conditions (F : Language.Matrix (Params m)) (a : Ask → Obj P) (r : Reply → Obj P) :=
  let g := rowValue F (a .index) (a .x) (a .d) (a .w)
  (r .fresh ⊆ᴮ topSet P 0 ⊓ (r .fresh ∈ᴮ a .collection)ᶜ) ⊓
  ((ordinalValue (a .index) ⟹ rowValue F (a .index) (r .x) (r .d) (r .w)) ⊓
  ((a .x ⊆ᴮ topSet P m ⟹ rowValue F (r .index) (a .x) (r .e) (r .u)) ⊓
  (((g ⊓ rowValue F (a .index) (a .y) (a .e) (a .u)) ⟹
    (a .x =ᴮ a .y ⊓ a .d =ᴮ a .e)) ⊓
  (((g ⊓ (singletonValue (a .d) ⊓ clubValue m (a .club))) ⟹ hitValue (a .x) (a .club)) ⊓
   ((g ⊓ a .d =ᴮ z P) ⟹ (clubValue m (r .club) ⊓ (hitValue (a .x) (r .club))ᶜ))))))

theorem theta_truth (F : Language.Matrix (Params m)) (v : α → Obj P)
    (a : Fin (m+1) → α) (t : Ask → α) (r : Reply → α) (h : v ∘ a = levels P m) :
    truth (theta F a t r) v = conditions F (v ∘ t) (v ∘ r) := by
  have e : v (a (Fin.last m)) = topSet P m := congrFun h (Fin.last m)
  have l : v (a 0) = topSet P 0 := congrFun h 0
  simp only [theta,Compiled.t_and,truth_imp,graph_truth F v a _ _ _ _ h,truth_ordinal,
    truth_sub,Compiled.t_neg,Compiled.t_mem,Compiled.t_eq,unit_truth,empty_truth,
    club_truth v _ _ e,meets_truth,e,l,conditions,clubValue,Function.comp_apply,imp]

omit [Nonempty P] in
theorem seek {I : Type*} (i : I) (t : Value P) (f : I → Value P)
    (h : ∀ q ≤ p, t.atCond q → dense q fun r => ∃ i, (f i).atCond r) :
    dense p fun r => ∃ i, (t ⟹ f i).atCond r := by
  intro q l
  obtain ⟨r,k,a|a⟩ := t.casesAt q
  · obtain ⟨s,u,j,b⟩ := h r (k.trans l) a r le_rfl
    exact ⟨s,u.trans k,j,right_at b⟩
  · exact ⟨r,k,i,left_at a⟩

def objects {J : Type} (x : J → Entry m P) (j : J) := (x j).val

theorem choose_replies (cap : Collects (base (n+1)) P) (rep : Realizes P F) (s : Preparation.NamedClauses n P)
    (a : Ask → Entry (n+1) P) (p : P) :
    dense p fun r => ∃ y : Reply → Entry (n+1) P,
      (conditions F (objects a) (objects y)).atCond r := by
  intro q l
  let x := a .x
  let j := a .index
  let d := a .d
  let w := a .w
  let g := rowValue F j.val x.val d.val w.val
  let I := Entry (n+1) P × Entry (n+1) P × Entry (n+1) P
  let T (v : I) := rowValue F j.val v.1.val v.2.1.val v.2.2.val
  let S (v : I) := rowValue F v.1.val x.val v.2.1.val v.2.2.val
  let N (c : Entry (n+1) P) := clubValue (n+1) c.val ⊓ (hitValue x.val c.val)ᶜ
  obtain ⟨fresh,hf⟩ := fresh s (a .collection)
  obtain ⟨r,k,t,ht⟩ := seek (p := q) (j,x,d) (ordinalValue j.val) T (by
    intro b _ h c e
    obtain ⟨u,v,X,D,W,H⟩ := total_rows (i := j) cap rep s h c e
    exact ⟨u,v,(X,D,W),H⟩) q le_rfl
  obtain ⟨u,v,o,ho⟩ := seek (p := r) (j,x,d) (x.val ⊆ᴮ topSet P (n+1)) S (by
    intro b _ h c e
    obtain ⟨u,v,J,D,W,H⟩ := onto_rows (x := x) rep s h c e
    exact ⟨u,v,(J,D,W),H⟩) r le_rfl
  obtain ⟨b,hb,c,hc⟩ := seek (p := u) x (g ⊓ d.val =ᴮ z P) N (fun _ _ h =>
    negative (i := j) (x := x) (d := d) (w := w) cap rep s h.1 h.2) u le_rfl
  refine ⟨b,hb.trans (v.trans k),reply j fresh t.1 t.2.1 t.2.2 o.1 o.2.1 o.2.2 c,
    hf b,Value.down _ (hb.trans v) ht,Value.down _ hb ho,?_,?_,hc⟩
  · apply (imp_at ..).mpr
    exact fun _ _ h => unique (i := j) (x := x) (d := d) (w := w)
      (y := a .y) (e := a .e) (u := a .u) cap rep s h.1 h.2
  · apply (imp_at ..).mpr
    exact fun _ _ h => positive (i := j) (x := x) (d := d) (w := w)
      (c := a .club) cap rep s h.1 h.2.1 h.2.2

abbrev cardSlot (m : ℕ) (j : Fin (m+1)) : U m ⊕ Reply := .inl (.inl j)
abbrev listSlot (m : ℕ) (j : Fin m) : U m ⊕ Reply := .inl (.inr (.inl j))
abbrev askSlot (m : ℕ) (j : Ask) : U m ⊕ Reply := .inl (.inr (.inr j))

def env (x : U m → Entry m P) (y : Reply → Entry m P) :=
  Sum.elim (objects x) (objects y)

def valid (x : U m → Entry m P) :=
  truth (FiniteHeight.check (cardSlot m) (listSlot m)) (env x fun _ => x (.inl 0))

theorem valid_eq (x : U m → Entry m P) (y : Reply → Entry m P) :
    truth (FiniteHeight.check (cardSlot m) (listSlot m)) (env x y) = valid x := by
  apply Value.ext
  intro p
  simp only [valid,FiniteHeight.check,Compiled.t_and,inf_at,every_truth,
    list_truth,truth_ordinal,Language.Matrix.omega,truth_limit,
    truth,Language.Matrix.add_none,env,cardSlot,listSlot]
  rfl

theorem body_value (F : Language.Matrix (Params m)) (x : U m → Entry m P)
    (y : Reply → Entry m P) :
    truth (sentence F).body (env x y) = valid x ⟹
      (escapeValue (fun j => (x (.inl j)).val) (y .escape).val ⊔
        truth (theta F (cardSlot m) (askSlot m) Sum.inr) (env x y)) := by
  change truth ((FiniteHeight.check (cardSlot m) (listSlot m)).imp
    ((escape (cardSlot m) (.inr .escape)).or _)) (env x y) = _
  rw [truth_imp,valid_eq,truth_or,escape_truth]
  rfl

theorem answer (lev : FiniteLevels P) (cap : Collects (base (n+1)) P) (rep : Realizes P F) (s : Preparation.NamedClauses n P)
    (x : U (n+1) → Entry (n+1) P) (p : P) :
    dense p fun q => ∃ y : Reply → Entry (n+1) P,
      (truth (sentence F).body (env x y)).atCond q := by
  intro q _
  obtain ⟨r,k,ok|bad⟩ := (valid x).casesAt q
  case inr =>
    exact ⟨r,k,fun _ => x (.inl 0),by rw [body_value]; exact left_at bad⟩
  by_cases h : ∃ f : Entry (n+1) P, ∃ t ≤ r,
      (escapeValue (fun j => (x (.inl j)).val) f.val).atCond t
  · obtain ⟨f,t,u,g⟩ := h
    exact ⟨t,u.trans k,fun _ => f,by rw [body_value]; exact right_at (left_at g)⟩
  push Not at h
  have eq := normalize lev cap (env x fun _ => x (.inl 0)) (cardSlot _) (listSlot _)
    (fun i => (x (.inl i)).property) ok h
  obtain ⟨t,u,y,g⟩ := choose_replies cap rep s (fun j => x (.inr (.inr j))) r r le_rfl
  refine ⟨t,u.trans k,y,?_⟩
  rw [body_value]
  apply right_at
  apply right_at
  let v : U (n+1) ⊕ Reply → Obj P := Sum.elim
    (Sum.elim (levels P (n+1)) (fun a => (x (.inr a)).val)) (objects y)
  apply truth_subst _ (v := v)
  · rw [theta_truth F v _ _ _ rfl]
    exact g
  · rintro ((i|i)|i)
    · exact eq_flip (Value.down _ u (eq i))
    · exact eq_refl _ _
    · exact eq_refl _ _

end Continuum.FiniteHeight.Template.Boolean
end
