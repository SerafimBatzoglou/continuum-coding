import SingularWideSlices
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks LevelTree
open SingularProduct (Twin)
open SingularProduct.Moving (Tag)
open Singular.Rows (Basic synBasic Extends IsNode Common Every SomeNode Shape Complete
  synShape synComplete synTr Deck Along Meet Extra ExtraMeet synDeck synMeet
  synAlong synExtra synExtraMeet side sides valuesOf atIdx)
variable {κ : Cardinal.{0}}
variable {n : Row κ} {M U L P G : Z} {T : Family n} {i : Labels n}

def Twice (M t r L P : Z) :=
  ∀ U ∈ M, Support M t U → ∀ i ∈ U, Every r L i fun a _ => Every r L i fun b _ =>
    ¬Common P i a b → ∀ F ∈ M, Deck r L U F → Along r L P F i a →
    ∀ G ∈ M, Extra r L P i b G →
      ∃ j ∈ r, ∃ k ∈ r, ¬j = k ∧ Meet r L P U F j k ∧ ExtraMeet r L P i G j k

def Gives (G : Z) (f : N n → (T i).Node) := ∀ j, pr (pt j) (nodeId (f j)) ∈ G
def Just (G : Z) (f : N n → (T i).Node) :=
  ∀ j (x : (T i).Node), pr (pt j) (nodeId x) ∈ G ↔ f j = x

theorem extraCode (l : Local κ M) (f : N n → (T i).Node) :
    ∃ G ∈ M, Just G f := by
  let g (j : N n) := pr (pt j) (nodeId (f j))
  refine ⟨ZFSet.range g,incl l (gather g (mk_ord_toType _).le fun _ => prSmall
    (ptSmall _) (ptSmall _)),?_⟩
  intro j x
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨k,e⟩
    obtain ⟨a,b⟩ := ZFSet.pair_inj.mp e
    obtain rfl := pt_inj a
    exact nodeInj b
  · rintro rfl
    exact ⟨_,rfl⟩

theorem extra_iff (h : Builds L P T) (b : (T i).Node) :
    Extra (heightSet n) L P (label i) (nodeId b) G ↔
      ∃ f : N n → (T i).Node, Gives G f ∧ ∀ j, f j ≤ b := by
  simp only [Extra,allPt,(h _).some,(h _).le]
  constructor
  · intro s
    choose f d k using s
    exact ⟨f,d,k⟩
  · exact fun ⟨f,d,k⟩ j => ⟨_,d j,k j⟩

theorem extra_joins (h : Builds L P T) {f : N n → (T i).Node} (b : Just G f) (j k : N n)
    (e : ExtraMeet (heightSet n) L P (label i) G (pt j) (pt k)) : Compatible (f j) (f k) := by
  simp only [ExtraMeet,(h _).some,(h _).common] at e
  obtain ⟨x,y,p,q,c⟩ := e
  rw [(b _ _).mp p,(b _ _).mp q]
  exact c

theorem twice_iff (l : Local κ M) (b : Builds L P T) :
    Twice M (widthSet n) (heightSet n) L P ↔ ∀ i, Twin (width n) T i := by
  rw [Twice,forSupports l]
  simp only [allSupport,(b _).every,(b _).common,exPt,pt_inj.eq_iff]
  constructor
  · intro h i u s m x y bad J big f g k
    obtain ⟨w⟩ := (le_def _ _).mp ((mk_ord_toType (ht n)).le.trans big)
    let a : u := ⟨i,m⟩
    obtain ⟨F,e,p⟩ := sliceCode l s (f ∘ w)
    obtain ⟨G,d,q⟩ := extraCode l (g ∘ w)
    have extra : Extra (heightSet n) L P (label i) (nodeId y) G :=
      (extra_iff b y).mpr ⟨g ∘ w,fun j => (q j _).mpr rfl,fun j => (k _).2⟩
    obtain ⟨j,t,ne,v,z⟩ := h u s a x y bad F e ((deck_iff b).mpr ⟨_,p.inc⟩)
      (p.along b a x fun j => (k (w j)).1 m) G d extra
    exact ⟨w j,w t,w.injective.ne ne,p.meet b j t v,extra_joins b q j t z⟩
  · intro h u s i x y bad F _ d a G _ e
    obtain ⟨f,p⟩ := (deck_iff b).mp d
    obtain ⟨g,q,r⟩ := (extra_iff b y).mp e
    obtain ⟨j,t,ne,v,z⟩ := h i.val u s i.property x y bad (mk_ord_toType (ht n)).ge f g
      (fun k => ⟨fun _ => p.along b i x a k,r k⟩)
    refine ⟨j,t,ne,p.meet b j t v,?_⟩
    simp only [ExtraMeet,(b _).some,(b _).common]
    exact ⟨_,_,q j,q t,z⟩

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e f g : W → Z}
set_option maxHeartbeats 1800000

theorem synIndependent (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) :
    Built v (fun w => IndependentM (a w) (b w) (c w) (d w) (e w)) := by
  unfold IndependentM
  repeat' first | apply synDeck | apply synMeet | apply synSupport | nodeStep

theorem synTwice (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) :
    Built v (fun w => Twice (a w) (b w) (c w) (d w) (e w)) := by
  unfold Twice
  repeat' first
    | apply synDeck | apply synMeet | apply synSupport | apply synAlong
    | apply synExtra | apply synExtraMeet | nodeStep

def Test (M t r L P : Z) :=
  (∀ i ∈ M, Label M t i → Basic r L P i ∧ Shape r L P i ∧ Complete M t r L P i) ∧
    IndependentM M t r L P ∧ Twice M t r L P

theorem synTest (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) :
    Built v (fun w => Test (a w) (b w) (c w) (d w) (e w)) := by
  unfold Test
  repeat' first
    | apply synBasic | apply synShape | apply synComplete
    | apply synIndependent | apply synTwice | apply synLabel | rowStep


end Singular.Wide
end
