import Continuum.RaisedSentence
import Mathlib.Order.FixedPoints

/-! Cantor–Bernstein for the exact Boolean name interface of the finite continuum proof. -/
noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values.CantorBernstein
open Value SmallName SmallName.Internal bSet BooleanTest.Game
variable {P I J : Type} [Preorder P] [Nonempty P]

/-- Mix a family which is coherent only below the given condition. -/
theorem localMix (p : P) (w : J → Value P) (u : J → Obj P)
    (agree : ∀ i j, ∀ q ≤ p, (w i).atCond q → (w j).atCond q → (u i =ᴮ u j).atCond q) :
    ∃ z : Obj P, ∀ i, ∀ q ≤ p, (w i).atCond q → (z =ᴮ u i).atCond q := by
  obtain ⟨z, hz⟩ := mixing_lemma (fun i => cone p ⊓ w i) u (by
    intro i j q h
    apply Value.regular
    intro r l
    obtain ⟨s, sr, sp⟩ := h.1.1 r l
    exact ⟨s,sr,agree i j s sp (Value.down _ (sr.trans l) h.1.2)
      (Value.down _ (sr.trans l) h.2.2)⟩)
  exact ⟨z, fun i q l b => hz i q ⟨fun r d => ⟨r,le_rfl,d.trans l⟩,b⟩⟩

/-- Choose the forward injection at i if every reverse predecessor already
occurs in the forward part. This condition is monotone on Boolean predicates. -/
def step (a : I → Obj P) (Y : J → Obj P) (f : J → I → Value P) :
    (I → Value P) →o (I → Value P) where
  toFun D i := ⨅ j, (f j i)ᶜ ⊔ ⨆ k, D k ⊓ (a k =ᴮ Y j)
  monotone' := by
    intro D E h i
    exact iInf_mono fun _ => sup_le_sup_left (iSup_mono fun k => inf_le_inf_right _ (h k)) _

theorem result : Jech32 := by
  intro P _ _ I J p Y a f sep inside emb
  let D := (step a Y f).lfp
  have rule (i : I) (q : P) : (D i).atCond q ↔
      ∀ j, ∀ r ≤ q, (f j i).atCond r → (⨆ k, D k ⊓ (a k =ᴮ Y j)).atCond r := by
    have de : D i = ⨅ j, (f j i)ᶜ ⊔ ⨆ k, D k ⊓ (a k =ᴮ Y j) :=
      congrFun (step a Y f).map_lfp.symm i
    rw [de,all_at]
    exact forall_congr' fun _ => imp_at ..
  have back (i : I) (q : P) (h : (D i)ᶜ.atCond q) : (⨆ j, f j i).atCond q := by
    apply (some_at ..).mpr
    intro r l
    by_contra bad
    apply h r l
    exact (rule i r).mpr fun j s e v => (bad ⟨s,e,j,v⟩).elim
  have exclude (i k : I) (j : J) (q : P) (l : q ≤ p) (b : (D i).atCond q)
      (c : (D k)ᶜ.atCond q) (d : (f j k).atCond q) (e : (a i =ᴮ Y j).atCond q) : False := by
    apply c q le_rfl
    apply (rule k q).mpr
    intro t r m h
    have eq := (emb.exactEq j t k k r (m.trans l) (Value.down _ m d) h).mpr rfl
    exact pick_at i ⟨Value.down _ m b,eq_trans (Value.down _ m e) eq⟩
  have mix (i : I) : ∃ z : Obj P, ∀ q ≤ p,
      ((D i).atCond q → (z =ᴮ a i).atCond q) ∧
      ((D i)ᶜ.atCond q → ∀ j, (f j i).atCond q → (z =ᴮ Y j).atCond q) := by
    let w : Option J → Value P := fun x => x.elim (D i) (fun j => (D i)ᶜ ⊓ f j i)
    let u : Option J → Obj P := fun x => x.elim (a i) Y
    obtain ⟨z,hz⟩ := localMix p w u (by
      intro x y q l b c
      cases x <;> cases y
      · exact eq_refl _ _
      · exact (c.1 q le_rfl b).elim
      · exact (b.1 q le_rfl c).elim
      · exact (emb.exactEq _ _ _ _ q l b.2 c.2).mpr rfl)
    exact ⟨z,fun q l => ⟨hz none q l, fun c j h => hz (some j) q l ⟨c,h⟩⟩⟩
  choose g hg using mix
  have distinct : Separated p g := by
    intro i k q l e
    obtain ⟨r,m,x⟩ := casesAt (D i) q
    obtain ⟨s,n,y⟩ := casesAt (D k) r
    have sl := n.trans (m.trans l)
    have es := Value.down _ (n.trans m) e
    rcases x with x | x <;> rcases y with y | y
    · exact sep i k s sl (eq_trans (eq_flip ((hg i s sl).1 (Value.down _ n x)))
        (eq_trans es ((hg k s sl).1 y)))
    · obtain ⟨t,b,j,v⟩ := (some_at ..).mp (back k s y) s le_rfl
      have z := Value.down _ (b.trans n) x
      exact (exclude i k j t (b.trans sl) z (Value.down _ b y) v
        (eq_trans (eq_flip ((hg i t (b.trans sl)).1 z)) (eq_trans (Value.down _ b es)
          ((hg k t (b.trans sl)).2 (Value.down _ b y) j v)))).elim
    · obtain ⟨t,b,j,v⟩ := (some_at ..).mp (back i r x) s n
      have z := Value.down _ b y
      exact (exclude k i j t (b.trans sl) z (Value.down _ (b.trans n) x) v
        (eq_trans (eq_flip ((hg k t (b.trans sl)).1 z)) (eq_trans (eq_flip (Value.down _ b es))
          ((hg i t (b.trans sl)).2 (Value.down _ (b.trans n) x) j v)))).elim
    · obtain ⟨t,b,j,v⟩ := (some_at ..).mp (back i r x) s n
      obtain ⟨u,c,j',v'⟩ := (some_at ..).mp (back k s y) t b
      have d := c.trans b
      have ul := d.trans sl
      exact (emb.exactEq j j' i k u ul (Value.down _ c v) v').mp
        (eq_trans (eq_flip ((hg i u ul).2 (Value.down _ (d.trans n) x) j (Value.down _ c v)))
          (eq_trans (Value.down _ d es) ((hg k u ul).2 (Value.down _ d y) j' v')))
  have forward (i : I) : (g i ∈ᴮ family Y).atCond p := by
    apply Value.regular
    intro q l
    obtain ⟨r,m,b|b⟩ := casesAt (D i) q
    · exact ⟨r,m,mem_subst (eq_flip ((hg i r (m.trans l)).1 b)) (eq_refl _ _)
        (Value.down _ (m.trans l) (inside i))⟩
    · obtain ⟨s,n,j,d⟩ := (some_at ..).mp (back i r b) r le_rfl
      exact ⟨s,n.trans m,mem_subst
        (eq_flip ((hg i s (n.trans (m.trans l))).2 (Value.down _ n b) j d))
        (eq_refl _ _) (family_entry Y j s)⟩
  have reverse (j : J) : (Y j ∈ᴮ family g).atCond p := by
    apply (family_mem ..).mpr
    intro q l
    obtain ⟨r,m,i,b⟩ := (some_at ..).mp (emb.total j) q l
    obtain ⟨s,n,c|c⟩ := casesAt (D i) r
    have sl := n.trans (m.trans l)
    · obtain ⟨t,d,k,w⟩ := (some_at ..).mp
        ((rule i s).mp c j s le_rfl (Value.down _ n b)) s le_rfl
      exact ⟨t,d.trans (n.trans m),k,eq_flip
        (eq_trans ((hg k t (d.trans sl)).1 w.1) w.2)⟩
    · exact ⟨s,n.trans m,i,eq_flip ((hg i s (n.trans (m.trans l))).2 c j (Value.down _ n b))⟩
  have eql : (family g =ᴮ family Y).atCond p := by
    rw [Internal.eq_iff]
    intro x q l
    constructor
    · intro h
      apply Value.regular
      intro r m
      obtain ⟨s,n,i,e⟩ := (family_mem ..).mp h r m
      exact ⟨s,n,mem_subst (eq_flip e) (eq_refl _ _)
        (Value.down _ (n.trans (m.trans l)) (forward i))⟩
    · intro h
      apply Value.regular
      intro r m
      obtain ⟨s,n,j,e⟩ := (family_mem ..).mp h r m
      exact ⟨s,n,mem_subst (eq_flip e) (eq_refl _ _)
        (Value.down _ (n.trans (m.trans l)) (reverse j))⟩
  exact fun q l => ⟨q,le_rfl,g,fun i k r m => distinct i k r (m.trans l),Value.down _ l eql⟩

#print axioms result
end Continuum.FiniteHeight.Values.CantorBernstein
end

namespace Continuum.FiniteHeight.Raised
open Cardinal Language SmallName.Internal Tower Fol
open Preparation.Batch (Fact3Over)
open StationaryName (Jech113aOver)

theorem threeInputs (n : ℕ) (h : 3 ≤ n) (mc : Values.Jech615)
    (rule : Fact3Over) (club : Jech113aOver) :
    ((Executable.generate n h).holds (Rel (Height.At (base n))) →
      ∀ j < n, (2 ^ ℵ_ (j : Ordinal.{0}) : Cardinal.{0}) = ℵ_ (n : Ordinal.{0})) ∧
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
      boolean_realize_sentence (_root_.V (Value R))
        (overH (n-1) (Executable.generate n h)) = ⊤ ∧
      ∀ j < n, boolean_realize_sentence (_root_.V (Value R)) (powerEq j n) = ⊤ :=
  generated n h Values.CantorBernstein.result mc rule club

#check threeInputs
#print axioms threeInputs
end Continuum.FiniteHeight.Raised
