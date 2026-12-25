module

public import Continuum.HeightTwo

/-! # Calculating unique intermediate values in existential syntax -/

@[expose] public section
namespace Continuum.FiniteHeight.Context
open Language
variable {height : ℕ}

universe u v
variable {Γ : Type u} {Δ : Type v} {C : Context height Γ} {D : Context height Δ}
variable {X : Type v} {a b d : Γ → V height}

def Ref.pair (z : C.Ref d) (x : C.Ref a) (y : C.Ref b) :
    C.Bounded (fun γ => d γ = FiniteHeight.pair (a γ) (b γ)) := by
  refine ⟨.pair z.slot x.slot y.slot,fun γ => ?_⟩
  rw [Matrix.eval_pair,z.valid,x.valid,y.valid]
  exact ⟨pair_eq,fun h => by rw [h]; exact pair_valid _ _⟩

abbrev given (C : Context height Γ) (a : Γ → V height) : Context height Γ where
  Slot := Option C.Slot
  env γ := Matrix.add (C.env γ) (a γ)

def known (C : Context height Γ) (a : Γ → V height) : (C.given a).Ref a := ⟨none,fun _ => rfl⟩

def Ref.keep (x : C.Ref a) (b : Γ → V height) : (C.given b).Ref a :=
  ⟨some x.slot, x.valid⟩

structure Term (C : Context height Γ) (a : Γ → V height) where
  graph : (C.bind id).Code (fun z => z.2 = a z.1)

def Ref.term (x : C.Ref a) : C.Term a :=
  ⟨((C.last id).eq (x.up id)).code⟩

namespace Term

def pull (t : C.Term a) (f : Δ → Γ) (r : C.Slot → D.Slot)
    (eq : ∀ δ i, D.env δ (r i) = C.env (f δ) i) :
    D.Term (fun δ => a (f δ)) := by
  refine ⟨⟨t.graph.formula.rename (Option.map r),fun z => ?_⟩⟩
  have h : (D.bind id).env z ∘ Option.map r = (C.bind id).env (f z.1,z.2) := by
    funext i
    cases i with
    | none => rfl
    | some i => exact eq _ i
  rw [Existential.holdsAt_rename,h]
  exact t.graph.correct _

def up (t : C.Term a) (e : X → V height) : (C.bind e).Term (fun z => a z.1) :=
  t.pull Prod.fst some (fun _ _ => rfl)

def extend (t : C.Term a) (R : V height → V height → X → Prop) : (C.extend R).Term (fun z => a z.1) :=
  t.pull Prod.fst (some ∘ some) (fun _ _ => rfl)

def keep (t : C.Term a) (b : Γ → V height) : (C.given b).Term a :=
  t.pull id some (fun _ _ => rfl)

def congr (t : C.Term a) (e : ∀ γ, a γ = b γ) : C.Term b :=
  ⟨t.graph.congr (fun z => by rw [e z.1])⟩

/-- Bind an intermediate result once. Correctness of the body is required
only when the result variable has its intended value. -/
def use (t : C.Term a) {p : Γ → Prop} (f : (C.given a).Code p) : C.Code p := by
  refine ⟨.ex (.and t.graph.formula f.formula),fun γ => ?_⟩
  simp only [Existential.holdsAt_ex,Existential.holdsAt_and]
  constructor
  · rintro ⟨y,hy,r⟩
    have eq := (t.graph.correct (γ,y)).mp hy
    change y = a γ at eq
    subst y
    exact (f.correct _).mp r
  · exact fun h => ⟨a γ,(t.graph.correct (γ,a γ)).mpr rfl,(f.correct γ).mpr h⟩

def pair (s : C.Term a) (t : C.Term b) :
    C.Term (fun γ => FiniteHeight.pair (a γ) (b γ)) := by
  let A := C.bind (id : V height → V height)
  let x := fun z : Γ × V height => a z.1
  let y := fun z : Γ × V height => b z.1
  exact ⟨(s.up id).use (((t.up id).keep x).use
    ((((C.last id).keep x).keep y).pair ((A.known x).keep y) ((A.given x).known y)).code)⟩

def memberIff (s : C.Term a) (B : C.Ref b) {p : Γ → Prop} (test : C.Bounded p) :
    C.Code (fun γ => p γ ↔ mem (a γ) (b γ)) :=
  s.use ((⟨test.formula.rename some,fun γ =>
    (Matrix.eval_rename ..).trans (test.correct γ)⟩ : (C.given a).Bounded p).iff
      ((C.known a).inside (B.keep a))).code

def succTest (x : C.Ref a) (y : C.Ref b) : C.Bounded (fun γ =>
    mem (a γ) (b γ) ∧ Checks.Subset mem (a γ) (b γ) ∧
      ∀ z, mem z (b γ) → z = a γ ∨ mem z (a γ)) :=
  (x.inside y).and ((x.subset y).and (y.ball
    (((C.last id).eq (x.up id)).or ((C.last id).inside (x.up id)))))

theorem succ_iff (x y z : V height) (hz : ∀ w, mem w z ↔ w = x ∨ mem w x) :
    (mem x y ∧ Checks.Subset mem x y ∧
      ∀ w, mem w y → w = x ∨ mem w x) ↔ y = z := by
  constructor
  · rintro ⟨m,s,h⟩
    apply FiniteHeight.ext
    intro w
    rw [hz]
    exact ⟨h _,fun h => h.elim (fun e => e.symm ▸ m) (s w)⟩
  · rintro rfl
    exact ⟨(hz _).mpr (.inl rfl),fun w h => (hz w).mpr (.inr h),fun w => (hz w).mp⟩

def successor (s : C.Term a) (h : ∀ γ z, mem z (b γ) ↔ z = a γ ∨ mem z (a γ)) :
    C.Term b := by
  let f := fun z : Γ × V height => a z.1
  exact ⟨(s.up id).use ((succTest ((C.bind id).known f) ((C.last id).keep f)).code.congr
    fun z => succ_iff _ _ _ (h z.1))⟩

open Ordinal
theorem ord_succ {o : Ordinal.{0}} {s t} (x : V height) :
    mem x (ord (Order.succ o) s) ↔ x = ord o t ∨ mem x (ord o t) := by
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := member_ord hx
    rcases (Order.lt_succ_iff.mp hj).eq_or_lt with e|l
    · subst j
      exact Or.inl rfl
    · exact Or.inr (by rw [mem_ord]; exact l)
  · rintro (rfl|h)
    · rw [mem_ord]; exact Order.lt_succ _
    · obtain ⟨j,hj,rfl⟩ := member_ord h
      rw [mem_ord]
      exact hj.trans (Order.lt_succ _)

noncomputable def zero (C : Context height Γ) : C.Term (fun _ => nat 0) := by
  let x := (C.bind id).last id
  refine ⟨((C.last id).ball (x.eq x).neg).code.congr ?_⟩
  have emp (z : V height) : ¬ mem z (nat (height := height) 0) := by
    intro hz
    obtain ⟨o,lt,_⟩ := member_ord hz
    rw [Nat.cast_zero] at lt
    exact not_lt_of_ge bot_le lt
  intro z
  constructor
  · intro h
    exact FiniteHeight.ext fun w => iff_of_false (fun m => h w m rfl) (emp w)
  · intro eq w hw
    exact (emp w (eq ▸ hw)).elim

noncomputable def numeral (C : Context height Γ) (n : ℕ) : C.Term (fun _ => nat n) :=
  match n with
  | 0 => zero C
  | n+1 => (numeral C n).successor fun _ z => by
    unfold nat
    simp only [← Order.succ_eq_add_one]
    exact ord_succ _

end Term
end Continuum.FiniteHeight.Context
