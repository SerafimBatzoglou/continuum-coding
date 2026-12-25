import Continuum.ComparisonValues

/-! # Reading functions and order comparisons from the graph slots -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}

namespace Compiled
open BooleanTest BooleanTest.Game BooleanTest.Eval
variable {a b : Ordinal.{0}} {I J : Type} {A : Coordinates P I} {B : Coordinates P J}

def graph (A : Coordinates P I) (B : Coordinates P J) (f : Obj P) (i : I) (j : J) :=
  link f (A.point i) (B.point j)

def bijective (g : I → J → Value P) :=
  (⨅ i, ⨆ j, g i j) ⊓ ((⨅ j, ⨆ i, g i j) ⊓ injection g)

def singleGraph (g : I → J → Value P) :=
  ⨅ i, ⨅ j, ⨅ k, (g i j)ᶜ ⊔ ((g i k)ᶜ ⊔ Value.const P (j = k))

def inverseGraph (g : I → J → Value P) :=
  ⨅ j, ⨅ i, ⨅ k, (g i j)ᶜ ⊔ ((g k j)ᶜ ⊔ Value.const P (i = k))

omit [Nonempty P] in
theorem single_inverse (g : I → J → Value P) :
    singleGraph g ⊓ inverseGraph g = injection g := by
  apply Value.ext
  intro p
  simp only [inf_at,singleGraph,inverseGraph,all_at,imp_at,injection_at,Value.const]
  constructor
  · rintro ⟨s,t⟩ i j a b q l h k
    exact ⟨by rintro rfl; exact s i a b q l h q le_rfl k,
      by rintro rfl; exact t a i j q l h q le_rfl k⟩
  · intro u
    exact ⟨fun i j k q l h r d y => (u i i j k r (d.trans l) (Value.down _ d h) y).mp rfl,
      fun j i k q l h r d y => (u i k j j r (d.trans l) (Value.down _ d h) y).mpr rfl⟩

theorem points_eq (A : Coordinates P I) (i j : I) :
    (A.point i =ᴮ A.point j) = Value.const P (i = j) :=
  Value.ext fun q => ⟨A.apart,fun e => (show i = j from e) ▸ eq_refl _ q⟩

theorem bij_slots (l : Enumeration a A.point) (r : Enumeration b B.point) (f : Obj P) :
    bij (ground P a) (ground P b) f = bijective (graph A B f) := by
  let L : tripleCtx.Ref Prod.fst := ⟨some false,fun _ => rfl⟩
  let R : tripleCtx.Ref (fun z => z.2.1) := ⟨some true,fun _ => rfl⟩
  let F : tripleCtx.Ref (fun z => z.2.2) := ⟨none,fun _ => rfl⟩
  let v : tripleCtx.Slot → Obj P := fun z => z.elim f (fun t => if t then ground P b else ground P a)
  change bij (v L.slot) (v R.slot) (v F.slot) = _
  rw [← bij_value L R F v,bijective,← single_inverse]
  simp only [Context.Ref.bij,Context.Bounded.and,Context.Ref.ball,Context.Ref.bex,
    Context.Ref.link,Context.Ref.eq,Context.Bounded.imp,Context.Ref.up,Context.last]
  have vl : v L.slot = ground P a := rfl
  have vr : v R.slot = ground P b := rfl
  simp (disch := simp only [Language.Matrix.add_some,vl,vr]) only [ball l,ball r,bex l,bex r,t_and,truth_link,truth_imp,t_eq,
    Language.Matrix.add_none,Language.Matrix.add_some,points_eq]
  rfl

theorem Maps.slot (l : Enumeration a A.point) (r : Enumeration b B.point)
    {f : Obj P} {i : I} {j : J} (h : (graph A B f i j).atCond p) :
    Maps (ground P a) (ground P b) f (A.point i) (B.point j) p := by
  obtain ⟨g,_,e⟩ := l.onto
  obtain ⟨s,_,d⟩ := r.onto
  refine ⟨?_,?_,h⟩
  · rw [← e i]; exact mem_lt (g i).toOrd.property p
  · rw [← d j]; exact mem_lt (s j).toOrd.property p

omit [Nonempty P] in
theorem agree_at (x y : Value P) :
    (agree x y).atCond p ↔ ∀ q ≤ p, x.atCond q ↔ y.atCond q := by
  simp only [agree,imp,inf_at,imp_at]
  exact ⟨fun h q l => ⟨h.1 q l,h.2 q l⟩,
    fun h => ⟨fun q l => (h q l).mp,fun q l => (h q l).mpr⟩⟩

omit [Nonempty P] in
theorem agree_eq (x y : Value P) : (x ⊓ y) ⊔ (xᶜ ⊓ yᶜ) = agree x y := by
  rw [agree,imp,imp,inf_sup_left,inf_sup_right,inf_sup_right,inf_compl_eq_bot,
    compl_inf_self,bot_sup_eq,sup_bot_eq,inf_comm x y,sup_comm]

def checkedOrder (i : Mu) (t : ℕ → Value P) (f : Obj P) :=
  bij (ground P Ordinal.omega0) (ground P (Ordinal.omega0 + indexOrd i)) f ⊓
    ⨅ a : ℕ, ⨅ b : ℕ, agree (t (Cantor.pair a b))
      (imageLt (ground P (Ordinal.omega0 + indexOrd i)) f (ground P a) (ground P b))

def target (P : Type) [Preorder P] [Nonempty P] (i : Mu) :=
  Coordinates.ord P (Ordinal.omega0 + indexOrd i)

theorem checkedOrder_eq (i : Mu) (t : ℕ → Value P) (f : Obj P) :
    checkedOrder i t f = orderName i t (graph (Coordinates.nat P) (target P i) f) := by
  let g := graph (Coordinates.nat P) (target P i) f
  have hn : Enumeration Ordinal.omega0 (Coordinates.nat P).point := naturals P
  have ho : Enumeration _ (target P i).point := ordinals P (Pattern.short i)
  rw [checkedOrder,orderName,← inf_assoc,← inf_assoc,inf_assoc (⨅ _, _)]
  change (_ ⊓ _) = (bijective g ⊓ _)
  rw [← bij_slots hn ho]
  apply Value.ext
  intro p
  rw [inf_at,inf_at]
  apply and_congr_right
  intro b
  have bj := b
  rw [bij_slots hn ho] at bj
  have cmp {q a z b' w} (l : q ≤ p) (x : (g a z).atCond q) (y : (g b' w).atCond q) :
      (imageLt (ground P (Ordinal.omega0 + indexOrd i)) f (ground P a) (ground P b')).atCond q ↔
        z < w := by
    have h := compare_images b l (Maps.slot hn ho x) (Maps.slot hn ho y)
    exact h.trans ⟨fun m => lt_of_mem m,fun m => mem_lt m q⟩
  simp only [all_at,imp_at,inf_at,agree_at,and_imp]
  constructor
  · intro h a b' z w q l x y
    have yes := (h a b' q l).trans (cmp l x y)
    by_cases m : z < w
    · simpa only [lit,decide_eq_true m,ite_true] using yes.mpr m
    · simp only [lit,decide_eq_false m,Bool.false_eq_true,ite_false]
      intro u d on
      exact m ((cmp (d.trans l) (Value.down _ d x) (Value.down _ d y)).mp
        ((h a b' u (d.trans l)).mp on))
  · intro h a b' q l
    have local_eq (u) (d : u ≤ q) : ∃ r ≤ u,
        (t (Cantor.pair a b')).atCond r ↔
          (imageLt (ground P (Ordinal.omega0 + indexOrd i)) f (ground P a) (ground P b')).atCond r := by
      obtain ⟨s,e,z,x⟩ := (some_at ..).mp ((all_at ..).mp bj.1 a) u (d.trans l)
      obtain ⟨r,j,w,y⟩ := (some_at ..).mp ((all_at ..).mp bj.1 b') s (e.trans (d.trans l))
      have rp := j.trans (e.trans (d.trans l))
      have on := h a b' z w r rp (Value.down _ j x) y
      refine ⟨r,j.trans e,?_⟩
      rw [cmp rp (Value.down _ j x) y]
      by_cases m : z < w
      · simp only [lit,decide_eq_true m,ite_true] at on
        exact iff_of_true on m
      · simp only [lit,decide_eq_false m,Bool.false_eq_true,ite_false] at on
        exact iff_of_false (on r le_rfl) m
    constructor
    · intro x
      apply Value.regular
      intro u d
      obtain ⟨r,j,e⟩ := local_eq u d
      exact ⟨r,j,e.mp (Value.down _ (j.trans d) x)⟩
    · intro y
      apply Value.regular
      intro u d
      obtain ⟨r,j,e⟩ := local_eq u d
      exact ⟨r,j,e.mpr (Value.down _ (j.trans d) y)⟩

end Compiled

end Continuum.SmallName
end
