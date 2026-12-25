module

public import Continuum.Existential

/-! # One bounded certificate for the key and decoder -/

@[expose] public section
namespace Continuum.Language.Assembly
open Hereditary

inductive Bit where | m | k | index
inductive Dec where | m | k | key | index | real
inductive Arg where | m | k | index | real

def bitArgs {α : Type*} (m k i : α) : Bit → α
  | .m => m
  | .k => k
  | .index => i

def decArgs {α : Type*} (m k a b x : α) : Dec → α
  | .m => m
  | .k => k
  | .key => a
  | .index => b
  | .real => x

def args {α : Type*} (m k b x : α) : Arg → α
  | .m => m
  | .k => k
  | .index => b
  | .real => x

/-- At a bit position there are two fixed tests for zero and one.
Their respective certificates can include the computation of the paired
index. The decoder uses the same candidate key for all its checks. -/
structure Tests where
  bit : Bool → Existential Bit
  decoder : Existential Dec

variable (t : Tests)

def row : Existential (Option (Option Arg)) :=
  let v := bitArgs (some (some Arg.m)) (some (some Arg.k)) none
  let yes : Matrix (Option (Option Arg)) := Matrix.mem none (some none)
  ((Existential.fromBounded yes).and ((t.bit true).rename v)).or
    ((Existential.fromBounded yes.neg).and ((t.bit false).rename v))

def formula : Existential Arg :=
  let sub := Existential.fromBounded (Matrix.subset none (some Arg.m))
  let all := Existential.all (some Arg.m) (row t)
  let d := t.decoder.rename
    (decArgs (some Arg.m) (some Arg.k) none (some Arg.index) (some Arg.real))
  Existential.ex (sub.and (all.and d))

def slots : Option Arg → Outer.Input
  | none => .proof
  | some .m => .m
  | some .k => .k
  | some .index => .index
  | some .real => .real

def certificate : Matrix Outer.Input := (formula t).check.rename slots

def select (m k a : H) : Prop :=
  ∀ i, mem i m →
    (mem i a ∧ (t.bit true).holds (bitArgs m k i)) ∨
    (¬ mem i a ∧ (t.bit false).holds (bitArgs m k i))

theorem row_iff (m k b x a i : H) :
    (row t).holds (Matrix.add (Matrix.add (args m k b x) a) i) ↔
      (mem i a ∧ (t.bit true).holds (bitArgs m k i)) ∨
      (¬ mem i a ∧ (t.bit false).holds (bitArgs m k i)) := by
  have h : Matrix.add (Matrix.add (args m k b x) a) i ∘
      bitArgs (some (some Arg.m)) (some (some Arg.k)) none = bitArgs m k i := by
    funext j
    cases j <;> rfl
  simp [row, h]

theorem eval (m k b x : H) :
    (∃ w, (certificate t).eval mem (Outer.args m k b x w)) ↔
    ∃ a, Checks.Subset mem a m ∧ select t m k a ∧ t.decoder.holds (decArgs m k a b x) := by
  have s (w) : Outer.args m k b x w ∘ slots = Matrix.add (args m k b x) w := by
    funext i
    rcases i with _|i
    · rfl
    · cases i <;> rfl
  have h (a) : Matrix.add (args m k b x) a ∘
      decArgs (some Arg.m) (some Arg.k) none (some Arg.index) (some Arg.real) =
      decArgs m k a b x := by
    funext j
    cases j <;> rfl
  simp only [certificate, Matrix.eval_rename, s]
  change (formula t).holds (args m k b x) ↔ _
  simp only [formula, Existential.holds_ex, Existential.holds_and, Existential.holds_fromBounded,
    Matrix.eval_subset, Existential.holds_all, Existential.holds_rename, Matrix.add_none,
    Matrix.add_some, h, row_iff, select]
  rfl

def sentence := Outer.sigma (certificate t)

theorem implication (h : (sentence t).holds mem) :
    (2 ^ Cardinal.aleph0 : Cardinal.{0}) = Cardinal.aleph 3 :=
  continuum _ h

open Cardinal Ordinal

/-- The ordinal index type enumerates all members of the internal ω₁. -/
noncomputable def atMu (i : Mu) : El M :=
  ⟨ord (indexOrd i) ((indexOrd_countable i).trans (aleph0_le_aleph _)), mem_ord.mpr (by
    have h := typein_lt_type (LT.lt : Mu → Mu → Prop) i
    unfold Mu at h
    rwa [type_toType] at h)⟩

theorem atMu_bij : Function.Bijective atMu := by
  constructor
  · intro i j h
    have eq := congrArg (fun x : El M => x.val.val) h
    exact typein_injective (LT.lt : Mu → Mu → Prop) (toZFSet_injective eq)
  · rintro ⟨x,hx⟩
    obtain ⟨a,lt,rfl⟩ := member_ord hx
    have h : a < typeLT Mu := by
      unfold Mu
      rw [type_toType]
      exact lt
    obtain ⟨i,rfl⟩ := typein_surj _ h
    exact ⟨i,rfl⟩

abbrev Key := {a : H // Checks.Subset mem a M}
def unpack (a : Key) : Set Mu := {i | mem (atMu i).val a.val}

theorem unpack_bij : Function.Bijective unpack := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply Hereditary.ext
    intro x
    by_cases hx : mem x M
    · obtain ⟨i,hi⟩ := atMu_bij.surjective ⟨x,hx⟩
      have he : mem (atMu i).val a.val ↔ mem (atMu i).val b.val := Set.ext_iff.mp h i
      rwa [hi] at he
    · exact iff_of_false (fun h => hx (a.property _ h)) (fun h => hx (b.property _ h))
  · intro a
    have sz : #a ≤ ℵ_ 2 := by
      exact (mk_le_of_injective (Subtype.val_injective (p := fun i => i ∈ a))).trans
        ((mk_ord_toType _).le.trans aleph12.le)
    obtain ⟨x,hx⟩ := collect (fun i : a => (atMu i.val).val) sz
    have sub : Checks.Subset mem x M := by
      intro u hu
      obtain ⟨i,rfl⟩ := (hx u).mp hu
      exact (atMu i.val).property
    refine ⟨⟨x,sub⟩, Set.ext fun i => (hx (atMu i).val).trans ?_⟩
    constructor
    · rintro ⟨j,eq⟩
      exact (show j.val = i from atMu_bij.injective (Subtype.ext eq)) ▸ j.property
    · exact fun hi => ⟨⟨i,hi⟩,rfl⟩

variable (pack : Mu × Bool ↪ Mu) (D : Set Mu → Lambda → RealCode → Prop)

/-- These are the two remaining correctness theorems for concrete syntax. -/
structure Correct : Prop where
  positive : ∀ (i : Mu) (b : Bool),
    (t.bit b).holds (bitArgs M K (atMu i).val) ↔ Test.E (pack (i,b))
  decoder : ∀ (a : Key) (i : Lambda) (x : RealCode),
    t.decoder.holds (decArgs M K a.val (ordinals i).val (reals x).val) ↔ D (unpack a) i x

theorem Correct.selection (h : Correct t pack D) (a : Key) :
    select t M K a.val ↔ Paired.Selects pack (unpack a) := by
  classical
  constructor
  · intro s i
    rcases s _ (atMu i).property with ⟨yes,p⟩ | ⟨no,p⟩
    · have eq : i ∈ unpack a := yes
      simpa [Paired.pick, eq] using (h.positive _ true).mp p
    · have eq : i ∉ unpack a := no
      simpa [Paired.pick, eq] using (h.positive _ false).mp p
  · intro s x hx
    obtain ⟨i,hi⟩ := atMu_bij.surjective ⟨x,hx⟩
    have he : (atMu i).val = x := congrArg Subtype.val hi
    rw [← he]
    by_cases e : i ∈ unpack a
    · exact Or.inl ⟨e,(h.positive i true).mpr (by simpa [Paired.pick,e] using s i)⟩
    · exact Or.inr ⟨e,(h.positive i false).mpr (by simpa [Paired.pick,e] using s i)⟩

theorem Correct.graph (h : Correct t pack D) (i : Lambda) (x : RealCode) :
    relation (certificate t) i x ↔ Paired.F pack D i x := by
  unfold relation
  rw [eval]
  constructor
  · rintro ⟨a,sub,s,d⟩
    let A : Key := ⟨a,sub⟩
    exact ⟨unpack A, (h.selection _ _ _ A).mp s, (h.decoder A _ _).mp d⟩
  · rintro ⟨a,s,d⟩
    obtain ⟨A,rfl⟩ := unpack_bij.surjective a
    exact ⟨A.val,A.property,(h.selection _ _ _ A).mpr s,(h.decoder A _ _).mpr d⟩

theorem Correct.holds (h : Correct t pack D) (key : Set Mu)
    (bits : {i | Test.E i} = Paired.target pack key)
    (size : (ℵ_ 3 : Cardinal.{0}) ≤ 𝔠) (r : Lambda → RealCode)
    (onto : Function.Surjective r) (read : ∀ b x, D key b x ↔ x = r b) :
    (sentence t).holds mem :=
  holds_of_enumeration (certificate t) pack D key (h.graph _ _ _) bits size r onto read

end Continuum.Language.Assembly
