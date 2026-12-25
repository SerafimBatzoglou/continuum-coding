import Continuum.TreeSlots

/-! # Each existential tree request in the recursive decoding formula -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
open Tower.Eval (Bits Proper Through Requests)
variable {i n : ℕ}

def requested (Z : Tower.Eval.Bits i P) (R : Requests i P) :=
  ⨅ k, ⨅ x, ⨅ y, reads (Z k x y) (R k x y)

def treeRequest (m : ℕ) (R : Requests i P) :=
  ⨆ A : Candidates (base m) P, ⨆ B : Candidates (base m) P,
    let L := relation i A.val
    let S := relation i B.val
    treeCheck L S ⊓ (requested (predicates L S) R ⊓ branchTest m L S)

theorem request_value (reg : RegularHeight (base i)) (h : base i ≤ base m)
    (R : Requests i P) : treeRequest m R = Tower.Eval.ask R := by
  apply Value.ext
  intro p
  constructor
  · intro g q l
    obtain ⟨r,k,A,u⟩ := (some_at ..).mp g q l
    obtain ⟨s,d,B,t,x,b⟩ := (some_at ..).mp u r le_rfl
    obtain ⟨w,a,C,z⟩ := (some_at ..).mp b s le_rfl
    have pr := check_iff.mp (Value.down _ a t)
    refine ⟨w,a.trans (d.trans k),_,pr,through_of_meets reg pr z,?_⟩
    simpa only [requested,all_at] using Value.down _ a x
  · intro g
    apply Value.regular
    intro q l
    obtain ⟨r,k,Z,pr,br,t⟩ := g q l
    obtain ⟨S,s⟩ := meets_of_through pr br
    obtain ⟨A,e⟩ := relation_surjective h (Z 2)
    obtain ⟨B,f⟩ := relation_surjective h (Z 1)
    refine ⟨r,k,pick_at A (pick_at B ?_)⟩
    dsimp only
    rw [e,f]
    refine ⟨check_iff.mpr (recovered pr),?_,?_⟩
    · simp only [requested,all_at]
      exact fun k x y => recovered_read pr k x y _ (t k x y)
    · let D := Tower.Full.points P i
      have sm := D.packed_write (Tower.inf m) ((mk_ord_toType _).le.trans h) (packed_point h) S
      apply pick_at (⟨_,sm⟩ : Candidates (base m) P)
      rw [Coordinates.trace_write]
      exact s

theorem some_tree (reg : RegularHeight (base i)) (h : base i ≤ base m)
    (c : C.Ref (fun _ => Codec.carrier h)) {g : Γ → Tower.Tree i → Prop}
    (f : (C.extend (Trees.Rep h)).Code (fun z => g z.1 z.2.x))
    (hc : v c.slot = ground P (base i).ord) (R : Requests i P)
    (body : ∀ A B : Candidates (base m) P,
      cert (base m) (add (add v A.val) B.val) f.formula =
        requested (predicates (relation i A.val) (relation i B.val)) R ⊓
        branchTest m (relation i A.val) (relation i B.val)) :
    cert (base m) v (Trees.someTree h c g f).formula = Tower.Eval.ask R := by
  rw [← request_value reg h]
  simp only [Trees.someTree,Context.two,Context.Bounded.code,cert_ex _ (Tower.inf m),
    cert_and _ (Tower.inf m),cert_fromBounded _ (Tower.inf m),treeRequest,body]
  apply iSup_congr
  intro A
  apply iSup_congr
  intro B
  exact congrArg (· ⊓ _) (tree_value (v := add (add v A.val) B.val) h
    ((c.up id).up id) ((C.last id).up id) ((C.bind id).last id) hc)

end Continuum.FiniteHeight.Values
end
