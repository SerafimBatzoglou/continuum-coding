import SingularWideModels
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks LevelTree
open SingularProduct (Twin)
open SingularProduct.Moving (Tag)
open Singular.Rows (Basic synBasic Extends IsNode Common Every SomeNode Shape Complete
  synShape synComplete synTr Deck Along Meet Extra ExtraMeet synDeck synMeet
  synAlong synExtra synExtraMeet side sides valuesOf atIdx)
variable {κ : Cardinal.{0}}
variable {n : Row κ} {M U : Z}
abbrev Family (n : Row κ) := Labels n → LevelTree (ht n)
abbrev Builds {n : Row κ} (L P : Z) (T : Family n) := ∀ i, Models L P (label i) (T i)
def Support (M t U : Z) := (¬FitsIn M t U) ∧ ∀ i ∈ U, Label M t i
def support (u : Set (Labels n)) := ZFSet.range fun i : u => label i.val
theorem supp_iff {u : Set (Labels n)} {i : Z} :
    i ∈ support u ↔ ∃ j : u, label j.val = i := ZFSet.mem_range

theorem allSupport {u : Set (Labels n)} {P : Z → Prop} :
    (∀ i ∈ support u, P i) ↔ ∀ j : u, P (label j.val) := by
  constructor
  · exact fun h j => h _ (supp_iff.mpr ⟨j,rfl⟩)
  · intro h i m
    obtain ⟨j,rfl⟩ := supp_iff.mp m
    exact h j

variable (l : Local κ M)
include l
theorem support_iff : (U ∈ M ∧ Support M (widthSet n) U) ↔
    ∃ u : Set (Labels n), #u < width n ∧ support u = U := by
  constructor
  · rintro ⟨m,t,h⟩
    let u : Set (Labels n) := {i | label i ∈ U}
    let f (i : u) := (Height.enum U).symm ⟨label i.val,i.property⟩
    have inj : Function.Injective f := by
      intro i j e
      exact Subtype.ext (labelsInj (congrArg Subtype.val ((Height.enum U).symm.injective e)))
    refine ⟨u,(mk_le_of_injective inj).trans_lt ((narrow l m).mp t),?_⟩
    ext i
    rw [supp_iff]
    constructor
    · rintro ⟨j,rfl⟩
      exact j.property
    · intro g
      obtain ⟨j,rfl⟩ := (label_iff l i).mp (h _ g)
      exact ⟨⟨j,g⟩,rfl⟩
  · rintro ⟨u,s,rfl⟩
    have m : support u ∈ M :=
      incl l (gather _ (s.le.trans (widthBound _)) fun j => labelSmall j.val)
    have c := ZFSet.lift_card_range_le (f := fun i : u => label i.val)
    simp only [Cardinal.lift_id] at c
    exact ⟨m,(narrow l m).mpr (c.trans_lt s),allSupport.mpr fun j =>
      (label_iff l _).mpr ⟨j.val,rfl⟩⟩

theorem forSupports {P : Z → Prop} :
    (∀ U ∈ M, Support M (widthSet n) U → P U) ↔
    ∀ u : Set (Labels n), #u < width n → P (support u) := by
  constructor
  · intro g u h
    obtain ⟨a,b⟩ := (support_iff l).mpr ⟨u,h,rfl⟩
    exact g _ a b
  · intro g U m h
    obtain ⟨u,s,rfl⟩ := (support_iff l).mp ⟨m,h⟩
    exact g u s

omit l
variable {W : Type 1} {α : Type} {v : Env W α} {a b c : W → Z}
theorem synLabel (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => Label (a w) (b w) (c w)) := by
  unfold Label
  repeat' first | apply synNum | matrixStep

theorem synSupport (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => Support (a w) (b w) (c w)) := by
  unfold Support
  repeat' first | apply synLabel | rowStep


section
variable {n : Row κ} {M U L P F : Z} {T : Family n} {u : Set (Labels n)}

def Includes (F : Z) (f : N n → Slice T u) :=
  ∀ j i, tr (pt j) (label i.val) (nodeId (f j i)) ∈ F
def Precise (F : Z) (f : N n → Slice T u) :=
  ∀ j (i : u) (x : (T i.val).Node),
    tr (pt j) (label i.val) (nodeId x) ∈ F ↔ f j i = x

theorem Precise.inc {f : N n → Slice T u} (h : Precise F f) : Includes F f :=
  fun _ _ => (h ..).mpr rfl

theorem sliceCode (l : Local κ M) (s : #u < width n) (f : N n → Slice T u) :
    ∃ F ∈ M, Precise F f := by
  let g (w : N n × u) := tr (pt w.1) (label w.2.val) (nodeId (f w.1 w.2))
  have sz : #(N n × u) ≤ ht n := by
    simp only [mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' (mk_ord_toType _).le (s.le.trans (widthBound n))).trans_eq
      (mul_eq_self (htReg n).unct.le)
  refine ⟨ZFSet.range g,incl l (gather g sz fun _ => trSmall
    (ptSmall _) (labelSmall _) (ptSmall _)),?_⟩
  intro j i x
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨k,a⟩,e⟩
    obtain ⟨p,c⟩ := ZFSet.pair_inj.mp e
    obtain ⟨e1,e2⟩ := ZFSet.pair_inj.mp p
    obtain rfl : k = j := pt_inj e1
    obtain rfl : a = i := Subtype.ext (labelsInj e2)
    exact nodeInj c
  · rintro rfl
    exact ⟨(j,i),rfl⟩

theorem deck_iff (m : Builds L P T) :
    Deck (heightSet n) L (support u) F ↔ ∃ f : N n → Slice T u, Includes F f := by
  simp only [Deck,allPt,allSupport,(m _).some]
  constructor
  · intro h
    choose f g using h
    exact ⟨f,g⟩
  · exact fun ⟨f,h⟩ j i => ⟨_,h j i⟩

variable {f : N n → Slice T u} (m : Builds L P T)
include m
theorem Includes.along (h : Includes F f) (i : u) (a : (T i.val).Node)
    (k : Along (heightSet n) L P F (label i.val) (nodeId a)) :
    ∀ j, f j i ≤ a := by
  simp only [Along,allPt,(m _).every,(m _).le] at k
  exact fun j => k j _ (h j i)

theorem Precise.along (h : Precise F f) (i : u) (a : (T i.val).Node)
    (k : ∀ j, f j i ≤ a) :
    Along (heightSet n) L P F (label i.val) (nodeId a) := by
  simp only [Along,allPt,(m _).every,(m _).le]
  exact fun j x e => (h j i x).mp e ▸ k j

theorem Includes.meet (h : Includes F f) (j k : N n) (c : Compatible (f j) (f k)) :
    Meet (heightSet n) L P (support u) F (pt j) (pt k) := by
  simp only [Meet,allSupport,(m _).some,(m _).common]
  obtain ⟨w,a,b⟩ := c
  exact fun i => ⟨_,_,h j i,h k i,w i,a i,b i⟩

theorem Precise.meet (h : Precise F f) (j k : N n)
    (c : Meet (heightSet n) L P (support u) F (pt j) (pt k)) : Compatible (f j) (f k) := by
  simp only [Meet,allSupport,(m _).some,(m _).common] at c
  have co (i : u) : Compatible (f j i) (f k i) := by
    obtain ⟨x,y,rfl',e,k'⟩ := c i
    rw [(h j i x).mp rfl',(h k i y).mp e]
    exact k'
  choose w a b using co
  exact ⟨w,a,b⟩

omit m
def IndependentM (M t r L P : Z) :=
  ∀ U ∈ M, Support M t U → ∀ F ∈ M, Deck r L U F →
    ∃ j ∈ r, ∃ k ∈ r, ¬j = k ∧ Meet r L P U F j k

theorem independent_iff (l : Local κ M) (b : Builds L P T) :
    IndependentM M (widthSet n) (heightSet n) L P ↔ Independent (width n) T := by
  rw [IndependentM,forSupports l]
  simp only [exPt,pt_inj.eq_iff]
  constructor
  · intro h u s f
    obtain ⟨F,d,e⟩ := sliceCode l s f
    obtain ⟨j,k,w,c⟩ := h u s F d ((deck_iff b).mpr ⟨f,e.inc⟩)
    exact ⟨j,k,w,e.meet b _ _ c⟩
  · intro h u s F _ d
    obtain ⟨f,e⟩ := (deck_iff b).mp d
    obtain ⟨j,k,w,c⟩ := h u s f
    exact ⟨j,k,w,e.meet b _ _ c⟩


end

end Singular.Wide
end
