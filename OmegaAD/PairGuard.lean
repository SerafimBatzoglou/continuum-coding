import OmegaAD.BasicTerms

/-! Two arbitrary set variables hold binary relations. Only their joint graph
on ordinal coordinates is tested. At any condition verifying the guard it
must be the actual maximum-lex map. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Value
namespace World
variable (w : World)
def pair (x y z : I) : Value w.P :=
  w.binary (.u .left) z x ⊓ w.binary (.u .right) z y

def total : Value w.P := ⨅ x, ⨅ y, ⨆ z, w.pair x y z
def onto : Value w.P := ⨅ z, ⨆ x, ⨆ y, w.pair x y z
def order : Value w.P := ⨅ a, ⨅ b, ⨅ i, ⨅ c, ⨅ d, ⨅ j,
  (w.pair a b i ⊓ w.pair c d j)ᶜ ⊔ const w.P (earlier a b c d ↔ i < j)
def guard : Value w.P := w.total ⊓ (w.onto ⊓ w.order)

variable {w} {p q : w.P} {a b c d i j : I}
theorem get (h : w.guard.atCond p) (a b : I) : ∃ r ≤ p, ∃ i, (w.pair a b i).atCond r :=
  (some_at ..).mp ((all_at ..).mp ((all_at ..).mp h.1 a) b) p le_rfl

theorem cover (h : w.guard.atCond p) (i : I) :
    ∃ r ≤ p, ∃ a b, (w.pair a b i).atCond r := by
  obtain ⟨q,k,a,t⟩ := (some_at ..).mp ((all_at ..).mp h.2.1 i) p le_rfl
  obtain ⟨r,l,b,u⟩ := (some_at ..).mp t q le_rfl
  exact ⟨r,l.trans k,a,b,u⟩

theorem compare (h : w.guard.atCond p) (x : (w.pair a b i).atCond p)
    (y : (w.pair c d j).atCond p) : ix a b < ix c d ↔ i < j := by
  have u := h.2.2
  simp only [order,all_at,imp_at] at u
  exact (ix_lt ..).trans (u a b i c d j p le_rfl ⟨x,y⟩)

theorem forced_rank (z : I) :
    ∀ {p : w.P} {a b i}, w.guard.atCond p → (w.pair a b i).atCond p →
      ix a b = z → i = z := by
  induction z using (wellFounded_lt (α := I)).induction with
  | h z ih =>
    intro p a b i h t e
    subst z
    rcases lt_trichotomy i (ix a b) with h'|h'|h'
    · obtain ⟨c,d,s⟩ := ix_onto i
      obtain ⟨r,k,j,y⟩ := get h c d
      have hr := w.guard.down k h
      have ji := (compare hr y (Value.down _ k t)).mp (s.trans_lt h')
      exact (ji.ne (ih i h' hr y s)).elim
    · exact h'
    · obtain ⟨r,k,c,d,y⟩ := cover h (ix a b)
      have hr := w.guard.down k h
      have l := (compare hr y (Value.down _ k t)).mpr h'
      exact (l.ne (ih _ l hr y rfl).symm).elim

theorem pair_at (h : w.guard.atCond p) : (w.pair a b i).atCond p ↔ i = ix a b := by
  constructor
  · exact fun t => forced_rank _ h t rfl
  · rintro rfl
    apply Value.regular
    intro q k
    obtain ⟨r,l,j,t⟩ := get (w.guard.down k h) a b
    obtain rfl := forced_rank _ (w.guard.down (l.trans k) h) t rfl
    exact ⟨r,l,t⟩

theorem of_correct (p : w.P) (ok : ∀ q ≤ p, ∀ a b i, (w.pair a b i).atCond q ↔ i = ix a b) :
    w.guard.atCond p := by
  simp only [guard,total,onto,order,inf_at,all_at,imp_at]
  refine ⟨?_,?_,?_⟩
  · intro a b
    exact (some_at ..).mpr fun q k => ⟨q,le_rfl,_,(ok q k a b _).mpr rfl⟩
  · intro i
    obtain ⟨a,b,rfl⟩ := ix_onto i
    exact (some_at ..).mpr fun q k => ⟨q,le_rfl,a,(some_at ..).mpr
      fun r m => ⟨r,le_rfl,b,(ok r (m.trans k) a b _).mpr rfl⟩⟩
  · intro a b i c d j q k v
    obtain ⟨t,u⟩ := v
    obtain rfl := (ok q k a b i).mp t
    obtain rfl := (ok q k c d j).mp u
    exact (ix_lt ..).symm
end World

def paired : Guard where
  holds w p := w.guard.atCond p
  down := fun l => Value.down _ l

variable {Γ : Type} {C : Context Γ} {g : Guard} {s t u : Γ → I}

def Term.pairT (x : Term g C s) (y : Term g C t) (z : Term g C u) :
    Test g C (fun w a => w.pair (s a) (t a) (u a)) :=
  (z.link (.u .left) x).and (z.link (.u .right) y)

def guardTest (g : Guard) (C : Context Γ) : Test g C (fun w _ => w.guard) := by
  let a := Term.last g C
  let b := Term.last g C.addVar
  let i := Term.last g C.addVar.addVar
  let c := Term.last g C.addVar.addVar.addVar
  let d := Term.last g C.addVar.addVar.addVar.addVar
  let j := Term.last g C.addVar.addVar.addVar.addVar.addVar
  unfold World.guard
  apply Test.and
  · unfold World.total
    apply Test.all
    apply Test.all
    apply Test.ex
    exact a.up.up.pairT b.up i
  apply Test.and
  · unfold World.onto
    apply Test.all
    apply Test.ex
    apply Test.ex
    exact b.up.pairT i a.up.up
  unfold World.order
  apply Test.all
  apply Test.all
  apply Test.all
  apply Test.all
  apply Test.all
  apply Test.all
  let A := a.up.up.up.up.up
  let B := b.up.up.up.up
  let X := i.up.up.up
  let D := c.up.up
  let E := d.up
  exact ((A.pairT B X).and (D.pairT E j)).imp (Fact.iffT (A.earlierT B D E) (X.lt j))

class HasPair (g : Guard) : Prop where
  ok : ∀ {w : World} {p : w.P}, g.holds w p → w.guard.atCond p

instance : HasPair paired := ⟨fun h => h⟩

def Term.ixT [HasPair g] (x : Term g C s) (y : Term g C t) :
    Term g C (fun a => ix (s a) (t a)) where
  graph := fun {_} {_} {_} h {_} z =>
    ((x.shift h).pairT (y.shift h) z.term).congr fun _ _ ok _ =>
      World.pair_at (HasPair.ok ok)

end OmegaAD.Logic
