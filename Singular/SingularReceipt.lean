import SingularBooleanEval
import SingularAnswer
noncomputable section
open scoped Flypitch bSet
namespace Singular.Recipe
open Continuum SmallName Internal Language Value Cardinal Godel SingularProduct BoolSet Read
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem)
variable {T : Trees} [Nonempty (Visible T)] {I α : Type} {U A X W : Z} {p : Visible T}

def origin : Language.Matrix Slot :=
  (Code.empty Slot.k).and (coversM Slot.k Slot.x Slot.w)

def core (a x r w : α) :=
  let up := fun i : α => some (some (some i))
  Language.Matrix.ex w (Language.Matrix.ex (some w) (Language.Matrix.ex (some (some w))
    (evalM (up a) (up r) (up x) (some (some none)) (some none) none)))

def resultM (a x w : α) :=
  let up := fun i : α => some (some (some i))
  Language.Matrix.ex w (Language.Matrix.ex (some w) (Language.Matrix.ex (some (some w))
    ((applyM origin (some (some none)) none none (some none)).and
     (core (up a) (up x) none (up w)))))

def receipt := resultM Slot.k Slot.x Slot.w

theorem originEval (e r t : Z) : run origin e r r t ↔
    e = ∅ ∧ (coversM Slot.k Slot.x Slot.w).eval belongs (slots e r r t) := by
  simp only [run,origin,Code.empty,Language.Matrix.eval_and,Language.Matrix.eval_all,
    Language.Matrix.eval_neg,Language.Matrix.eval_eq,not_true_eq_false,belongs,slots,empty_iff]

theorem resultEval (a x w : α) (v : α → Z) (small : Inside (v w))
    (h : (resultM a x w).eval belongs v) :
    ∃ r : V, ClassOf ∅ r.val ∧ value (v a) r.val = v x := by
  simp only [resultM,core,Language.Matrix.eval_ex,Language.Matrix.eval_and,applyEval,
    originEval,meaning,add_some,add_none,belongs] at h
  obtain ⟨e,_,t,ht,r,hr,⟨rfl,o⟩,U,_,D,_,F,_,g⟩ := h
  let R : V := ⟨_,small.mem hr⟩
  let E : V := ⟨∅,by rw [height]; exact smallEmpty (aleph0_le_aleph _)⟩
  let W : V := ⟨_,small.mem ht⟩
  refine ⟨R,(atSingular E R).mp ⟨W,(Language.Matrix.absolute closed _ _).mpr ?_⟩,unique g⟩
  have eq : Subtype.val ∘ slots E R R W = slots (∅ : Z) r r t := by
    funext i
    cases i <;> rfl
  rw [eq]
  exact o

def GroundL := ∀ r : Z, Inside r → ClassOf ∅ r

theorem traceOf (l : GroundL) (r : Z) (h : Inside r) :
    ∃ t : Z, Inside t ∧ run origin ∅ r r t := by
  let R : V := ⟨_,h⟩
  let E : V := ⟨∅,by rw [height]; exact smallEmpty (aleph0_le_aleph _)⟩
  obtain ⟨t,f⟩ := (atSingular E R).mpr (l r h)
  have eq : Subtype.val ∘ slots E R R t = slots (∅ : Z) r r t.val := by
    funext i
    cases i <;> rfl
  refine ⟨t.val,t.property,(originEval ..).mpr ⟨rfl,?_⟩⟩
  rw [← eq]
  exact (Language.Matrix.absolute closed _ _).mp f

theorem coreAt (a x r w : α) (v : α → Obj (Visible T)) (g : I → Name T)
    (tr : U.IsTransitive) (ha : v a = record T)
    (sub : ∀ i, children g (g i)) (i : I) (m : translate (g i) ∈ U)
    (hr : v r = name _ (translate (g i))) (hx : v x = (g i).interpretation)
    (hu : (name _ U ∈ᴮ v w).atCond p) (hd : (objects g ∈ᴮ v w).atCond p)
    (hf : (relation g ∈ᴮ v w).atCond p) :
    (truth (core a x r w) v).atCond p := by
  unfold core
  refine witnessAt _ _ _ _ hu (witnessAt _ _ _ (objects g) hd
    (witnessAt _ _ _ (relation g) hf ?_))
  let k := fun j : α => some (some (some j))
  let l := add (add (add v (name _ U)) (objects g)) (relation g)
  exact evalAt (k a) (k r) (k x) (some (some none)) (some none) none l g tr rfl ha
    rfl rfl sub i m hr hx p

theorem receiptAt (l : GroundL) (z : Name T) :
    ∃ h : Candidates K (Visible T), ∀ p : Visible T,
      (truth receipt (slots (record T) z.interpretation z.interpretation h.val)).atCond p := by
  obtain ⟨I,sz,g,sub,i,rfl⟩ := descend z
  obtain ⟨U,small,tr,m⟩ := room g sz
  obtain ⟨t,st,ok⟩ := traceOf l _ (translated (g i))
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  let ground (r : Z) (s : Inside r) : Candidates K (Visible T) :=
    ⟨name _ r,packed inf (by rw [← height]; exact s)⟩
  let E := ground ∅ (by rw [height]; exact smallEmpty inf)
  let D := ground t st
  let R := ground _ (translated (g i))
  let W := ground U small
  let B : Candidates K (Visible T) := ⟨_,(bagSize g sz).1⟩
  let F : Candidates K (Visible T) := ⟨_,(bagSize g sz).2⟩
  let six : Fin 6 → Candidates K (Visible T) := ![E,D,R,W,B,F]
  let h : Candidates K (Visible T) :=
    ⟨family (Subtype.val ∘ six),Packed.of_family inf _ (mk_lt_aleph0.le.trans inf)
      (fun j => (six j).property)⟩
  refine ⟨h,?_⟩
  intro p
  have inc := fun j => family_entry (Subtype.val ∘ six) j p
  unfold receipt resultM
  refine witnessAt _ _ _ (name _ ∅) (inc 0) (witnessAt _ _ _ (name _ t) (inc 1)
    (witnessAt _ _ _ (name _ (translate (g i))) (inc 2) ?_))
  rw [t_and,inf_at,applied]
  constructor
  · simp only [add_some,add_none,groundTest]
    exact ok
  · apply coreAt _ _ _ _ _ g tr _ sub i (m i)
    · rfl
    · rfl
    · exact inc 3
    · exact inc 4
    · exact inc 5
    · rfl

theorem covers (l : GroundL) (cap : Collects K (Visible T))
    (x : Candidates K (Visible T)) (p : Visible T) :
    ∃ q ≤ p, ∃ h : Candidates K (Visible T),
      (truth receipt (slots (record T) x.val x.val h.val)).atCond q := by
  have m := x.property.in_domain (aleph0_le_aleph _) cap le_rfl p
  obtain ⟨q,k,z,eq⟩ := (family_mem ..).mp m p le_rfl
  obtain ⟨h,u⟩ := receiptAt l z.name
  refine ⟨q,k,h,truth_subst _ (u q) ?_⟩
  intro j
  cases j
  · exact eq_refl _ _
  · exact eq_flip eq
  · exact eq_flip eq
  · exact eq_refl _ _

end Singular.Recipe
end
