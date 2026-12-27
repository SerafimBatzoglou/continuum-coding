import SingularWideTickets
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Tickets
open Continuum SmallName Internal Language Value Cardinal Godel
open SingularProduct.Moving (Tag Scale Wiring Columns Stage Book signed select Sep)
open Recipe (decision demand fires activeM activeAt unfoldFires joinEmpty joinOne joinTwo)
variable {κ : Cardinal.{0}} {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {R : Type} [Preorder R] {w : Wiring κ R (Columns κ)}
    {α : Type} {U B D : Z}

open BoolSet (name)
variable [Nonempty (Stage S T w)]

def bookName (S : Scale κ) (T : SingularProduct.Moving.Table κ)
    (w : Wiring κ R (Columns κ)) [Nonempty (Stage S T w)] :=
  (zone S).record ((select w).stored S T)

def evaluate (S : Scale κ) (T : SingularProduct.Moving.Table κ)
    (w : Wiring κ R (Columns κ)) [Nonempty (Stage S T w)] (d : Z × Z) :=
  fires (bookName S T w) d.1 d.2

theorem decisionVal (x : Continuum.Index κ) (b : Bool) :
    evaluate S T w (decision ((zone S).address (.flag x)) b) =
      signed (((select w).stored S T).bit x) b := by
  cases b <;> simp only [evaluate,decision,ite_true,Bool.false_eq_true,ite_false,unfoldFires,
    joinEmpty,joinOne,bot_sup_eq,sup_bot_eq,bookName,Zone.address,Zone.record,Zone.write_mem,
    Zone.codeAt,Zone.entry,signed]

theorem demandVal (n : ℕ) (i : Tag (S.prev n)) (a : (SingularProduct.Moving.rows S T n i).Node) :
    evaluate S T w (demand ((zone S).address (.flag ((S.page n i.1).key S.singular))) i.2
      ((zone S).address (.cell (S.page n i.1) a.height a.val))) =
    (select w).asks S T n i a := by
  obtain ⟨z,b⟩ := i
  cases b <;> simp only [evaluate,demand,ite_true,Bool.false_eq_true,ite_false,unfoldFires,
    joinEmpty,joinOne,joinTwo,sup_bot_eq,bookName,Zone.address,Zone.record,Zone.write_mem,
    Zone.codeAt,Zone.entry,SingularProduct.Moving.Selector.asks,Book.side,signed,compl_compl]
  exact sup_comm _ _

theorem readCone (s : Sep R) (p q : Stage S T w) :
    (∀ i, present q i → (evaluate S T w (clause q i)).atCond p) ↔
    (Value.cone q).atCond p := by
  rw [SingularProduct.Moving.Selector.cone_iff s]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · have t := h (.inl ()) trivial
      rw [clause,decisionVal] at t
      exact t
    · intro x b m
      have t := h (.inr (.inl (x,b))) m
      rw [clause,decisionVal] at t
      exact t
    intro n i m
    have t := h (.inr (.inr ⟨n,i⟩)) m
    rw [clause,demandVal] at t
    exact t
  rintro ⟨h,f,g⟩ (_|(⟨x,b⟩|⟨n,i⟩)) m
  · rw [clause,decisionVal]
    exact h
  · rw [clause,decisionVal]
    exact f x b m
  rw [clause,demandVal]
  exact g n i m

theorem conditionVal (s : Sep R) (u a t : α) (v : α → Obj (Stage S T w)) (q : Stage S T w)
    (hu : v u = name _ U) (ha : v a = bookName S T w) (ht : v t = name _ (condition q))
    (tr : U.IsTransitive) (m : condition q ∈ U) :
    truth (activeM u a t) v = Value.cone q := by
  apply Value.ext
  intro p
  rw [activeAt _ _ _ _ hu ht tr m,ha,← readCone s]
  constructor
  · intro h i e
    exact h _ _ ((condIff q).mpr ⟨i,e,rfl⟩)
  · intro h b d e
    obtain ⟨i,l,k⟩ := (condIff q).mp e
    have j := h i l
    rw [k] at j
    exact j


end Singular.Wide.Tickets
end
