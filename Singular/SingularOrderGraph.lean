import SingularOverL
/-! A bounded graph for the enumeration used in both orders. Its only
external input besides position and value is the set K of smaller ordinals. -/
noncomputable section
namespace Singular.Orders
open Continuum Language Godel Ranks Syntax Cardinal Ordinal
abbrev μ := Order.succ K
theorem big : ℵ₀ < μ := (aleph0_le_aleph _).trans_lt (Order.lt_succ K)
abbrev Pos := I μ

def Canonical (A : V) :=
  Code.Works (Read.test Rows.queries) A ∧
  (∀ B, Code.Works (Read.test Rows.queries) B → B = A) ∧
  ∀ x : V, Recipe.Source A x

def Gets (k i r W : Z) := ∃ δ ∈ W, i ∈ δ ∧ FitsIn W δ k ∧
  ∃ e ∈ W, ∃ H ∈ W, ∃ F ∈ W, SomeQ W fun G =>
    Program δ e H F G ∧ r ∈ H ∧ pr i r ∈ F

def Raw (k i z W : Z) :=
  ∃ a ∈ W, ∃ t ∈ W, (Read.test Rows.queries).eval belongs (slots k a a t) ∧
  ∃ r ∈ W, ∃ w ∈ W, Gets k i r w ∧ ∃ U ∈ W, ∃ D ∈ W, ∃ F ∈ W, Recipe.Eval a r z U D F

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e f : W → Z}
set_option maxHeartbeats 1600000

theorem synEval (A : Term v a) (B : Term v b) (C : Term v c) (D : Term v d)
    (E : Term v e) (F : Term v f) :
    Built v (fun w => Recipe.Eval (a w) (b w) (c w) (d w) (e w) (f w)) := by
  obtain ⟨i,h⟩ := A
  obtain ⟨j,g⟩ := B
  obtain ⟨k,l⟩ := C
  obtain ⟨m,n⟩ := D
  obtain ⟨p,q⟩ := E
  obtain ⟨r,s⟩ := F
  exact ⟨Recipe.evalM i j k m p r,fun w => by rw [Recipe.meaning,h,g,l,n,q,s]⟩

theorem synGets (k : Term v a) (i : Term v b) (r : Term v c) (u : Term v d) :
    Built v (fun w => Gets (a w) (b w) (c w) (d w)) := by
  unfold Gets
  repeat' first | apply synProgram | apply synFits | quadStep

theorem synRaw (k : Term v a) (i : Term v b) (r : Term v c) (u : Term v d) :
    Built v (fun w => Raw (a w) (b w) (c w) (d w)) := by
  unfold Raw
  repeat' first | apply synGets | apply synEval | apply synFour | matrixStep

theorem gets (i r : Z) : (∃ W, Gets top.val i r W) ↔
    ∃ j : Pos, pt j = i ∧ listing big.le j = r := by
  constructor
  · rintro ⟨W,δ,_,m,⟨f,_,inj⟩,e,_,H,_,F,_,G,_,p,h,t⟩
    have s : δ ∈ μ.ord.toZFSet := (ordMem p.1).mpr
      (Order.lt_succ_iff.mpr (((FiniteHeight.Unified.inject_iff ..).mp ⟨f,inj⟩).trans_eq top_card))
    obtain ⟨j,rfl⟩ := pt_onto ((ZFSet.isOrdinal_toZFSet _).isTransitive _ s m)
    exact ⟨j,rfl,(programExact big.le s p _ m _ h t).symm⟩
  · rintro ⟨j,rfl,rfl⟩
    let δ := insert (pt j) (pt j)
    have o : δ.IsOrdinal := ZFSet.isOrdinal_succ (ZFSet.isOrdinal_toZFSet _)
    have m : pt j ∈ δ := by simp [δ]
    have s : δ ∈ μ.ord.toZFSet := by
      have eq : δ = (Order.succ (Continuum.Index.rank j)).toZFSet := by
        rw [Order.succ_eq_add_one,toZFSet_add_one]
        rfl
      rw [eq,toZFSet_mem_toZFSet_iff]
      exact (isSuccLimit_ord big.le).succ_lt (Continuum.Index.rank_lt j)
    obtain ⟨H,F,G,p⟩ := programExists big.le o s
    obtain ⟨f,inj⟩ := (FiniteHeight.Unified.inject_iff δ top.val).mpr
      ((Order.lt_succ_iff.mp ((ordMem o).mp s)).trans_eq top_card.symm)
    refine ⟨{δ,f,∅,H,F,G.a,G.b,G.x,G.y},δ,?_,m,⟨f,?_,inj⟩,∅,?_,H,?_,F,?_,G,?_,p,
      programOnto big.le s p j m⟩ <;> simp [Below]

def raw (A : V) (j : Pos) := Recipe.value A.val (listing big.le j)

theorem raw_iff {A : V} (h : Canonical A) (i z : Z) :
    (∃ W, Raw top.val i z W) ↔ ∃ j : Pos, pt j = i ∧ raw A j = z := by
  constructor
  · rintro ⟨W,a,_,t,_,u,r,_,w,_,q,U,_,D,_,F,_,ev⟩
    have v := ((Read.existsTest Rows.queries _ _).mp ⟨t,u⟩).2
    let B : V := ⟨a,Singular.sub v.1.1 top.property⟩
    have eq : a = A.val := congrArg Subtype.val (h.2.1 B ((Read.works _ _).mpr v))
    obtain ⟨j,rfl,rfl⟩ := (gets i r).mp ⟨w,q⟩
    rw [eq] at ev
    exact ⟨j,rfl,Recipe.unique ev⟩
  · rintro ⟨j,rfl,rfl⟩
    obtain ⟨t,u⟩ := (Read.existsTest Rows.queries top.val A.val).mpr
      ⟨ZFSet.isOrdinal_toZFSet _,(Read.works _ _).mp h.1⟩
    let r := listing big.le j
    obtain ⟨w,q⟩ := (gets (pt j) r).mpr ⟨j,rfl,rfl⟩
    obtain ⟨U,D,F,ev⟩ := Recipe.evalExists A.val r
    refine ⟨{A.val,t,r,w,U,D,F},A.val,?_,t,?_,u,r,?_,w,?_,q,U,?_,D,?_,F,?_,ev⟩ <;> simp

end Singular.Orders
end
