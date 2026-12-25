module

public import Continuum.Vectors
public import Continuum.Enumeration

/-!
# The graph in V using just K

A positive test can be asked of arbitrary sets in the ambient universe.
The list of cardinal candidates is anchored at the last entry. The
transitive set covers both the output data and the original witness.
-/

@[expose] public section
namespace Continuum.FiniteHeight.Lookup
open Language Template

inductive Slot where
  | k | b | x | d

def params {α : Type*} (k b x d : α) : Slot → α
  | .k => k
  | .b => b
  | .x => x
  | .d => d

variable {m : ℕ} (F : Matrix (Params m)) {W : Type 1}

abbrev Slots (m : ℕ) := ((Option Slot ⊕ Fin (m+1)) ⊕ Fin m) ⊕ Fin 3

def raw : Matrix (Slots m) :=
  let v : Slot → Slots m := fun i => .inl (.inl (.inl (some i)))
  let a : Fin (m+1) → Slots m := fun i => .inl (.inl (.inr i))
  let l : Fin m → Slots m := fun i => .inl (.inr i)
  let w : Slots m := .inr 0
  let z : Slots m := .inr 1
  let f : Slots m := .inr 2
  (check a l).and ((Matrix.eq (a (Fin.last m)) (v .k)).and
    ((Matrix.trans z).and ((Matrix.inj z (v .k) f).and
      ((Matrix.mem (v .b) z).and ((Matrix.mem (v .x) z).and
        ((Matrix.mem (v .d) z).and ((Matrix.mem w z).and
          (graph F a (v .b) (v .x) (v .d) w))))))))

def formula : Existential Slot :=
  ⟨Matrix.vec none (Matrix.vec (.inl none) (Matrix.vec (.inl (.inl none)) (raw F)))⟩

def Data (R : W → W → Prop) (k b x d : W) (a : Fin (m+1) → W)
    (l : Fin m → W) (t : Fin 3 → W) :=
  Lists R a l ∧ a (Fin.last m) = k ∧ Checks.Trans R (t 1) ∧ Checks.Inj R (t 1) k (t 2) ∧
    R b (t 1) ∧ R x (t 1) ∧ R d (t 1) ∧ R (t 0) (t 1) ∧ Template.Graph F R a b x d (t 0)

theorem formula_eval (R : W → W → Prop) (k b x d bag : W) :
    (formula F).check.eval R (Matrix.add (params k b x d) bag) ↔
      ∃ a : Fin (m+1) → W, (∀ i, R (a i) bag) ∧
      ∃ l : Fin m → W, (∀ i, R (l i) bag) ∧
      ∃ t : Fin 3 → W, (∀ i, R (t i) bag) ∧ Data F R k b x d a l t := by
  simp only [formula,Matrix.eval_vec,raw,Matrix.eval_and,check_eval,Matrix.eval_eq,
    Matrix.eval_trans,Matrix.eval_inj,Matrix.eval_mem,graph_eval]
  rfl

theorem graph_absolute (b x d w : V m) :
    Template.Graph F mem (trueAt m) b x d w ↔
      Template.Graph F belongs (fun i => r i.val) b.val x.val d.val w.val := by
  let v := args (trueAt m) b x d w
  let p : Matrix (Params m) := graph F (m := m) Sum.inl (.inr .index) (.inr .x) (.inr .bit) (.inr .proof)
  have h := p.absolute (closed m) v
  unfold p at h
  rw [graph_eval,graph_eval] at h
  exact h

theorem sound {b x d : ZFSet.{0}} (h : (formula F).inV (params (r m) b x d)) :
    ∃ B X D : V m, B.val = b ∧ X.val = x ∧ D.val = d ∧ G F B X D := by
  obtain ⟨bag,h⟩ := h
  obtain ⟨a,_,l,_,t,_,ok,eq,tr,inj,hb,hx,hd,hw,g⟩ := (formula_eval F belongs _ _ _ _ bag).mp h
  have size := Existential.size_of_inj inj
  unfold r at size
  rw [Ordinal.card_toZFSet,Cardinal.card_ord] at size
  have inside (y : ZFSet.{0}) (hy : y ∈ t 1) : In m y := Height.inside tr size y (tr y hy)
  rw [show a = fun i => r i.val from funext (sole ok eq)] at g
  exact ⟨⟨b,inside b hb⟩,⟨x,inside x hx⟩,⟨d,inside d hd⟩,rfl,rfl,rfl,⟨_,inside _ hw⟩,
    (graph_absolute F _ _ _ _).mpr g⟩


open Cardinal

theorem wrap {I : Type} [Finite I] (a : I → V m) :
    ∃ z f : V m, Checks.Trans mem z ∧ Checks.Inj mem z (top m) f ∧ ∀ i, mem (a i) z := by
  obtain ⟨y,h⟩ := collect a (mk_lt_aleph0.le.trans (aleph0_le_aleph _))
  obtain ⟨z,tr,lt,hy⟩ := Height.cover (aleph0_le_aleph _) _ y.property
  have size := Order.lt_succ_iff.mp lt
  let Z : V m := ⟨z,Height.inside tr size _ (fun _ h => h)⟩
  obtain ⟨f,hf⟩ := (inj_iff Z (top m)).mpr (by rw [top_card]; exact size)
  exact ⟨Z,f,fun x hx u hu => tr x.val hx hu,hf,
    fun i => tr y.val hy ((h _).mpr ⟨i,rfl⟩)⟩

theorem complete {b x d : V m} (g : G F b x d) :
    (formula F).inClass (params (top m) b x d) := by
  obtain ⟨w,hw⟩ := g
  obtain ⟨l,ok,_⟩ := valid (m := m)
  obtain ⟨z,f,tr,inj,h⟩ := wrap (m := m) ![b,x,d,w]
  let t : Fin 3 → V m := ![w,z,f]
  let all := Sum.elim (trueAt m) (Sum.elim l t)
  obtain ⟨bag,hb⟩ := collect all (mk_lt_aleph0.le.trans (aleph0_le_aleph _))
  refine ⟨bag,(formula_eval F mem _ _ _ _ _).mpr
    ⟨trueAt m,fun i => (hb _).mpr ⟨.inl i,rfl⟩,
    l,fun j => (hb _).mpr ⟨.inr (.inl j),rfl⟩,
    t,fun k => (hb _).mpr ⟨.inr (.inr k),rfl⟩,
    ok,rfl,tr,inj,h 0,h 1,h 2,h 3,hw⟩⟩

theorem ambient {b x d : ZFSet.{0}} :
    (formula F).inV (params (r m) b x d) ↔
      ∃ B X D : V m, B.val = b ∧ X.val = x ∧ D.val = d ∧ G F B X D := by
  refine ⟨sound F,?_⟩
  rintro ⟨B,X,D,rfl,rfl,rfl,g⟩
  have h := (formula F).upward (closed m) _ (complete F g)
  have eq : Subtype.val ∘ params (top m) B X D = params (r m) B.val X.val D.val := by
    funext i
    cases i <;> rfl
  rwa [eq] at h

theorem internal (b x d : V m) :
    (formula F).inClass (params (top m) b x d) ↔ G F b x d := by
  refine ⟨fun h => ?_,complete F⟩
  have raw := (formula F).upward (closed m) _ h
  have eq : Subtype.val ∘ params (top m) b x d = params (r m) b.val x.val d.val := by
    funext i
    cases i <;> rfl
  rw [eq] at raw
  obtain ⟨B,X,D,hb,hx,hd,g⟩ := (ambient F).mp raw
  rwa [Subtype.ext hb,Subtype.ext hx,Subtype.ext hd] at g

end Continuum.FiniteHeight.Lookup
