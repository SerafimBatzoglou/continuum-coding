import Continuum.OrdinalCalculations

/-! # Both polarities of the arithmetic comparisons and the pairing term -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}
namespace Compiled
open Hereditary BooleanTest.Game
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}

def Signs {g : Γ → Prop} (f : C.Both g) (v : C.Slot → Obj P) (x : Value P) (p : P) :=
  ((val v f.yes.formula).atCond p ↔ x.atCond p) ∧
    ((val v f.no.formula).atCond p ↔ (xᶜ).atCond p)

variable {s : C.Term a} {t : C.Term b}

theorem Computes.relation {R : BRel} {r : Binary P} (rd : Reads R r)
    (h : Computes s v x p) (g : Computes t v y p) :
    Signs (s.relation t R) v (r x y) p := by
  let A := (C.known a).keep b
  let B := (C.given a).known b
  constructor
  · simp only [Context.Term.relation]
    rw [h.use,(g.keep a x).use]
    simp only [val,Context.Bounded.code,cert_fromBounded _ Packing.bk]
    rw [rd A B]
    rfl
  · simp only [Context.Term.relation]
    rw [h.use,(g.keep a x).use]
    simp only [val,Context.Bounded.code,cert_fromBounded _ Packing.bk,Context.Bounded.neg,
      t_neg]
    rw [rd A B]
    rfl

theorem Computes.link (h : Computes s v x p) (g : Computes t v y p) (Z : C.Ref d) :
    Signs (s.link t Z) v (bSet.pair x y ∈ᴮ v Z.slot) p := by
  constructor <;> simp only [Context.Term.link] <;> rw [h.use,(g.keep a x).use]
  · simp only [val,Context.Bounded.code,cert_fromBounded _ Packing.bk,Context.Ref.link,truth_link]
    rfl
  · simp only [val,Context.Bounded.code,cert_fromBounded _ Packing.bk,Context.Bounded.neg,
      Context.Ref.link,t_neg,truth_link]
    rfl

variable {i k : Γ → ℕ} {X : C.Term (fun γ => nat (i γ))} {Y : C.Term (fun γ => nat (k γ))}
    {l r : ℕ}

theorem Computes.natEq (h : Computes X v (ground P l) p) (g : Computes Y v (ground P r) p) :
    Signs (X.natEq Y) v (Value.const P (l = r)) p := by
  rw [← nat_eq]
  exact Computes.relation Reads.eq h g

theorem Computes.natLt (h : Computes X v (ground P l) p) (g : Computes Y v (ground P r) p) :
    Signs (X.natLt Y) v (Value.const P (l < r)) p := by
  have e : (ground P l ∈ᴮ ground P r) = Value.const P (l < r) :=
    Value.ext fun q => ⟨fun m => Nat.cast_lt.mp (lt_of_mem m),fun m => mem_lt (Nat.cast_lt.mpr m) q⟩
  rw [← e]
  exact Computes.relation Reads.lt h g

theorem Computes.pairNat (h : Computes X v (ground P l) p) (g : Computes Y v (ground P r) p)
    (o : C.Ref (fun _ => O)) (ho : v o.slot = ground P Ordinal.omega0) :
    Computes (X.pairNat Y o) v (ground P (Cantor.pair l r)) p := by
  let a := X.plus Y
  let rhs := (a.times (a.plus (Context.Term.numeral C 1))).plus
    ((Context.Term.numeral C 2).times Y)
  have b := h.plus g
  have m : Computes rhs v (ground P ((l+r)*(l+r+1)+2*r : ℕ)) p :=
    (b.times (b.plus (numeral_value _ 1 p))).plus ((numeral_value _ 2 p).times g)
  refine ⟨small_nat P _,fun z q d => ?_⟩
  let D := C.bind (id : H → H)
  let Z := (C.last id).up nat
  let N := D.last nat
  let f := ((Context.Term.numeral (D.bind nat) 2).times N.term).natEq ((rhs.up id).up nat)
  let body := ((Z.eq N).code.and f.yes).formula
  change (cert _ (add v z.val)
    (.ex ((Existential.fromBounded (.mem none (some (some o.slot)))).and body))).atCond q ↔ _
  rw [someOf (naturals P) _ _ _ (show add v z.val (some o.slot) = _ from ho)]
  have eq (i : ℕ) (u : P) (k : u ≤ q) :
      (cert (ℵ_ 2) (add (add v z.val) (ground P i)) body).atCond u ↔
        (z.val =ᴮ ground P i).atCond u ∧ 2*i = (l+r)*(l+r+1)+2*r := by
    let env := add (add v z.val) (ground P i)
    have n : Computes N.term env (ground P i) u := ref_value N (small_nat P i) u
    have a' := (numeral_value (C := D.bind nat) env 2 u).times n
    have b' := (((m.down (k.trans d)).up id z.val).up nat (ground P i))
    change (cert _ _ ((Existential.fromBounded (.eq (some none) none)).and f.yes.formula)).atCond u ↔ _
    rw [cert_and _ Packing.bk,cert_fromBounded _ Packing.bk,truth,inf_at]
    exact and_congr Iff.rfl (a'.natEq b').1
  rw [some_at]
  constructor
  · intro w
    apply Value.regular
    intro u k
    obtain ⟨s,j,i,b⟩ := w u k
    obtain ⟨t,e⟩ := (eq i s (j.trans k)).mp b
    rw [← Cantor.equation] at e
    exact ⟨s,j,(show i = Cantor.pair l r by omega) ▸ t⟩
  · exact fun w u k => ⟨u,le_rfl,_,(eq _ u k).mpr ⟨Value.down _ k w,Cantor.equation _ _⟩⟩

end Compiled

end Continuum.SmallName
end
