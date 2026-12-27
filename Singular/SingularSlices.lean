import SingularRowSupport
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read
open LevelTree
variable {n : ℕ} {M U L P F : Z} {T : Family n} {u : Set (Labels n)}

def Deck (r L U F : Z) :=
  ∀ j ∈ r, ∀ i ∈ U, SomeNode r L i fun x _ => tr j i x ∈ F
def Along (r L P F i a : Z) :=
  ∀ j ∈ r, Every r L i fun x _ => tr j i x ∈ F → Extends P i x a
def Meet (r L P U F j k : Z) :=
  ∀ i ∈ U, SomeNode r L i fun x _ => SomeNode r L i fun y _ =>
    tr j i x ∈ F ∧ tr k i y ∈ F ∧ Common P i x y

def Includes (F : Z) (f : N n → Slice T u) :=
  ∀ j i, tr (pt j) (label i.val) (nodeId (f j i)) ∈ F
def Precise (F : Z) (f : N n → Slice T u) :=
  ∀ j (i : u) (x : (T i.val).Node),
    tr (pt j) (label i.val) (nodeId x) ∈ F ↔ f j i = x

theorem Precise.inc {f : N n → Slice T u} (h : Precise F f) : Includes F f :=
  fun _ _ => (h ..).mpr rfl

theorem sliceCode (l : Local K M) (s : #u < width n) (f : N n → Slice T u) :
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

theorem independent_iff (l : Local K M) (b : Builds L P T) :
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

end Singular.Rows
end
