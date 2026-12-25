module

public import Continuum.NamedExact

/-! # Evaluating the source rules on the bits of a named presentation -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open Value Language Source Presented

variable {P : Type} [Preorder P] {p q : P} {u : Seq}

def lit (x : Value P) (b : Bool) : Value P := if b then x else xᶜ

theorem lit_unique {x : Value P} {a b : Bool}
    (h : (lit x a).atCond q) (k : (lit x b).atCond q) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (h q le_rfl k).elim
  · exact (k q le_rfl h).elim
  · rfl

/-- The name t is the pullback of the fixed order u along F. -/
def Reads (F : PermutationAt p) (u : Seq) (t : ℕ → Value P) : Prop :=
  ∀ q ≤ p, ∀ a b i j, (F.graph a i).atCond q → (F.graph b j).atCond q →
    (lit (t (Cantor.pair a b)) (u (Cantor.pair i j))).atCond q

def induced (F : PermutationAt p) (u : Seq) (n : ℕ) : Value P :=
  ⨆ ij : {x : ℕ × ℕ // u (Cantor.pair x.1 x.2) = true},
    F.graph (Cantor.unpair n).1 ij.val.1 ⊓ F.graph (Cantor.unpair n).2 ij.val.2

theorem reads_induced (F : PermutationAt p) (u : Seq) : Reads F u (induced F u) := by
  intro q qp a b i j hi hj
  simp only [induced,Cantor.unpair_pair]
  cases h : u (Cantor.pair i j)
  · intro r rq yes
    obtain ⟨s,sr,⟨⟨k,l⟩,e⟩,hk,hl⟩ := (some_at ..).mp yes r le_rfl
    have sp := sr.trans (rq.trans qp)
    have ik : i = k := (F.bij s sp _ _ _ _ (Value.down _ (sr.trans rq) hi) hk).mp rfl
    have jl : j = l := (F.bij s sp _ _ _ _ (Value.down _ (sr.trans rq) hj) hl).mp rfl
    exact Bool.false_ne_true (h.symm.trans (by rw [ik,jl]; exact e))
  · apply (some_at ..).mpr
    exact fun r rq => ⟨r,le_rfl,⟨(i,j),h⟩,Value.down _ rq hi,Value.down _ rq hj⟩

/-- Evaluation by the finitely many queried bit positions. -/
def evaluate (t : ℕ → Value P) (s : Finset ℕ) (φ : Seq → Prop) : Value P :=
  ⨆ a : {w // φ w}, ⨅ i : ↥s, lit (t i.val) (a.val i.val)

variable {t : ℕ → Value P} {F : PermutationAt p}

theorem approx (h : Reads F u t) (qp : q ≤ p) {e} (he : F.Traces q e)
    (s : Finset ℕ) : ∃ r ≤ q, ∀ i ∈ s, (lit (t i) (word u e i)).atCond r := by
  let k (i) := max (Cantor.unpair i).1 (Cantor.unpair i).2
  obtain ⟨r,rq,g⟩ := he (s.sup k)
  refine ⟨r,rq,?_⟩
  intro i hi
  have l : k i ≤ s.sup k := Finset.le_sup hi
  have see := h r (rq.trans qp) _ _ _ _
    (g _ ((le_max_left _ _).trans l)).1 (g _ ((le_max_right _ _).trans l)).1
  rwa [Cantor.pair_unpair] at see

theorem trace_lit (h : Reads F u t) (qp : q ≤ p) {e} (he : F.Traces q e)
    {i b} (v : (lit (t i) b).atCond q) : word u e i = b := by
  obtain ⟨r,rq,hg⟩ := approx h qp he {i}
  exact lit_unique (hg _ (Finset.mem_singleton_self _)) (Value.down _ rq v)

theorem evaluate_iff (h : Reads F u t) (qp : q ≤ p) (s : Finset ℕ) (φ : Seq → Prop)
    (locality : ∀ a b, (∀ i ∈ s, a i = b i) → φ a → φ b) :
    (evaluate t s φ).atCond q ↔ ∀ e, F.Traces q e → φ (word u e) := by
  rw [evaluate,some_at]
  constructor
  · intro hit e he
    obtain ⟨r,rq,v⟩ := approx h qp he s
    obtain ⟨z,zr,a,ha⟩ := hit r rq
    refine locality a.val _ ?_ a.property
    intro i hi
    exact lit_unique ((all_at ..).mp ha ⟨i,hi⟩) (Value.down _ zr (v i hi))
  · intro all r rq
    obtain ⟨e,he⟩ := F.trace (rq.trans qp)
    obtain ⟨z,zr,hg⟩ := approx h (rq.trans qp) he s
    exact ⟨z,zr,⟨_,all e (he.weaken rq)⟩,(all_at ..).mpr (fun i => hg i i.property)⟩

theorem length_local {a b : Seq} {n j i : ℕ} (h : a (depth i) = b (depth i))
    (e : label n j = i) : (spine a).len n = (spine b).len n := by
  rw [← e,depth_label] at h
  simp [Forest.len,spine,h]

theorem active_local {a b : Seq} {i} (h : a (depth i) = b (depth i)) :
    Block.Active (serial a) i → Block.Active (serial b) i := by
  rw [active_iff,active_iff]
  rintro (h|h|⟨n,j,l,e⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨n,j,l.trans_eq (length_local h e),e⟩)

theorem around_local {a b : Seq} {i j} (h : a (depth i) = b (depth i)) :
    Around a i j → Around b i j := by
  rintro ⟨n,k,l,e,d⟩
  have eq := length_local h e
  exact ⟨n,k,l.trans_eq eq,e,by rwa [← eq]⟩

theorem adj_local {a b : Seq} {i j} (hi : a (depth i) = b (depth i))
    (hj : a (depth j) = b (depth j)) :
    Adj a i j → Adj b i j :=
  Or.imp (around_local hi) (Or.imp (around_local hj) id)

theorem rule_local {a b : Seq} {i j k} (hi : a (depth i) = b (depth i))
    (hj : a (depth j) = b (depth j)) (hk : a (depth k) = b (depth k)) :
    Rule a i j k → Rule b i j k := by
  rintro ⟨x,y,z,d,h⟩
  refine ⟨active_local hi x,active_local hj y,active_local hk z,d,?_⟩
  exact Or.imp id (Or.imp id (Or.imp id (Or.imp (And.imp id (adj_local hj hk))
    (Or.imp (And.imp id (adj_local hi hk)) (And.imp id (adj_local hi hj)))))) h

theorem live_iff (h : Reads F u t) (qp : q ≤ p) (i : ℕ) :
    Live u F i q ↔ (evaluate t {depth i} (fun a => Block.Active (serial a) i)).atCond q :=
  (evaluate_iff h qp _ _ fun _ _ eq => active_local (eq _ (by simp))).symm

theorem linked_iff (h : Reads F u t) (qp : q ≤ p) (i j k : ℕ) :
    Linked u F i j k q ↔
      (evaluate t {depth i,depth j,depth k}
        (fun a => Block.Edge (serial a) (pattern a) i j k)).atCond q := by
  simp only [edge_iff]
  exact (evaluate_iff h qp _ _ fun _ _ eq =>
    rule_local (eq _ (by simp)) (eq _ (by simp)) (eq _ (by simp))).symm

end Continuum.BooleanTest
end
