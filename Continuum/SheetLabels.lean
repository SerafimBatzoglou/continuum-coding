import Continuum.SheetSlots

/-! # A dense set of tables using three indices in one catalog -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


namespace Sheet
variable {a c : Sheet E D}


open scoped Classical
variable {τ ν : Cardinal.{0}} {I J : Type}

variable {B : Catalog P κ τ} {inf : ℵ₀ ≤ τ} {succ : κ = Order.succ τ}

abbrev Label (κ : Cardinal.{0}) := Index κ × Index κ × Index κ

theorem few (succ : κ = Order.succ τ) {α : Type} (sz : #α < κ) :
    #α ≤ τ := Order.lt_succ_iff.mp (sz.trans_eq succ)

theorem rows (inf : ℵ₀ ≤ τ) (succ : κ = Order.succ τ) (h : Index κ) :
    #(Iic h) ≤ τ := by
  have reg : RegularHeight κ := by
    subst κ
    exact ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  exact few succ (Table.Cond.bound_rows reg h)

def Saved (B : Catalog P κ τ) (inf : ℵ₀ ≤ τ) (succ : κ = Order.succ τ)
    (a : Sheet E D) (k : Label κ) :=
  (∀ x : Bool, ∀ i ≤ a.height, ∀ j < a.limit,
    Same a.first
      (B (if x then k.1 else k.2.1)
        (slot inf _ (rows inf succ a.height) i)
        (slot inf _ (few succ (Index.small a.limit)) j)) (a.ink i j x)) ∧
  ∀ b ∈ a.support, ∀ i ≤ a.height,
    Same a.first
      (B k.2.2 (slot inf _ (few succ a.small) b)
        (slot inf _ (rows inf succ a.height) i)) (a.visits b i)

theorem save (all : Complete B) (inf : ℵ₀ ≤ τ) (succ : κ = Order.succ τ)
    (a : Sheet E D) : ∃ c ≤ a, ∃ k, Saved B inf succ c k := by
  have row := rows inf succ a.height
  have col := few succ (Index.small a.limit)
  obtain ⟨p,l,u,f⟩ := code all inf row col (fun i j => a.ink i j true) a.first
  obtain ⟨q,d,v,g⟩ := code all inf row col (fun i j => a.ink i j false) p
  obtain ⟨r,e,w,t⟩ := code all inf (few succ a.small) row a.visits q
  have k := e.trans (d.trans l)
  refine ⟨a.move r k,a.move_le _ k,(u,v,w),?_,t⟩
  intro x i m j n s z
  cases x
  · exact g i m j n s (z.trans e)
  exact f i m j n s (z.trans (e.trans d))

theorem Saved.move {k : Label κ} (s : Saved B inf succ a k) (l : p ≤ a.first) :
    Saved B inf succ (a.move p l) k :=
  ⟨fun x i m j n q d => s.1 x i m j n q (d.trans l),
    fun b m i n q d => s.2 b m i n q (d.trans l)⟩



theorem Saved.matches_at {k : Label κ} (s : Saved B inf succ a k) (t : Saved B inf succ c k)
    (ht : a.height = c.height) (lt' : a.limit = c.limit)
    (onRoot : ∀ b ∈ a.support ∩ c.support,
      slot inf _ (few succ a.small) b = slot inf _ (few succ c.small) b)
    (l : p ≤ a.first) (d : p ≤ c.first) : a.Matches c p := by
  refine ⟨ht,?_,?_⟩
  · intro i m j x q e
    by_cases n : j < a.limit
    · have u := s.1 x i m j n q (e.trans l)
      have v := t.1 x i (m.trans ht.le) j (n.trans_eq lt') q (e.trans d)
      simp only [ht,lt'] at u
      exact u.symm.trans v
    constructor
    · intro bad
      exact False.elim (n (a.bounded q (e.trans l) i j x bad).2)
    · intro bad
      exact False.elim (n ((c.bounded q (e.trans d) i j x bad).2.trans_eq lt'.symm))
  intro b u i m q e
  have f := s.2 b u.1 i m q (e.trans l)
  have g := t.2 b u.2 i (m.trans ht.le) q (e.trans d)
  simp only [onRoot b u,ht] at f
  exact f.symm.trans g

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
