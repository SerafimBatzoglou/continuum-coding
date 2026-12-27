import SingularFresh
/-! Singular version of the finite-block transfer in Continuum.BlockValues. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Transfer
open Continuum SmallName Internal Language Value Cardinal Godel SingularProduct Read Shared
open SmallName.Compiled (t_and t_mem t_neg)
open FiniteHeight.Template.Boolean (truth_sub)
open BooleanTest.Game (left_at right_at)
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P] {α : Type} {p : P}
  {Q : Queries} {T : Trees} [Nonempty (Visible T)]

theorem trees (inf : ℵ₀ ≤ κ) (cap : Collects κ P) {I : Type} [Fintype I] (y : I → Candidates κ P) (p : P) :
    ∃ r ≤ p, ∃ t : I → Tree κ P, ∀ i,
      ((y i).val =ᴮ (t i).name.interpretation).atCond r := by
  classical
  suffices h : ∀ s : Finset I, ∃ r ≤ p, ∃ t : I → Tree κ P, ∀ i ∈ s,
      ((y i).val =ᴮ (t i).name.interpretation).atCond r by
    obtain ⟨r,l,t,u⟩ := h Finset.univ
    exact ⟨r,l,t,fun i => u i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,fun _ => .node ∅ (fun j => j.property.elim)
      (fun j => j.property.elim),by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,l,t,u⟩ := ih
    have m := (y a).property.in_domain inf cap le_rfl r
    obtain ⟨v,k,b,e⟩ := (family_mem ..).mp m r le_rfl
    refine ⟨v,k.trans l,Function.update t a b,?_⟩
    intro i hi
    by_cases eq : i = a
    · rw [eq,Function.update_self]
      exact e
    · rw [Function.update_of_ne eq]
      exact Value.down _ k (u i ((Finset.mem_insert.mp hi).resolve_left eq))


def Answered {U E : Type} [Fintype U] [Fintype E] (P : Type) [Preorder P] [Nonempty P]
    (κ : Cardinal.{0}) (φ : PiTwo U E) :=
  ∀ x : U → Candidates κ P, ∀ p : P, ∃ r ≤ p, ∃ y : E → Candidates κ P,
    (truth φ.body (Sum.elim (Subtype.val ∘ x) (Subtype.val ∘ y))).atCond r

theorem relative {U E : Type} [Fintype U] [Fintype E] {φ : PiTwo U E}
    (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (h : Answered P κ φ) :
    truth φ.relative (fun _ => SmallName.domain κ P) = ⊤ := by
  rw [SmallName.domain,relative_truth]
  apply top_unique
  intro p _
  apply (all_at ..).mpr
  intro a
  apply (some_at ..).mpr
  intro q _
  let x : U → Candidates κ P := fun i => ⟨_,subtree inf (a i).name⟩
  obtain ⟨r,k,y,g⟩ := h x q
  obtain ⟨v,b,t,e⟩ := trees inf cap y r
  refine ⟨v,b.trans k,t,truth_subst _ (Value.down _ b g) ?_⟩
  rintro (i|i)
  · exact eq_refl _ _
  · exact e i

def Coverage (R : Language.Matrix Slot) (T : Trees) [Nonempty (Visible T)] :=
  ∀ x : Candidates K (Visible T), ∀ p : Visible T, ∃ q ≤ p, ∃ h : Candidates K (Visible T),
    (truth R (slots (BoolSet.record T) x.val x.val h.val)).atCond q

theorem ordinary (Q : Queries) :
    ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K →
    (tau Q receipt).holds (Rel (Height.At (Order.succ K))) → 2 ^ ν = Order.succ K := by
  rw [succ_aleph]
  exact fun ν lo hi h => Shared.plateau Q h ν lo hi

def bundle (e t h : Candidates K P) : Candidates K P :=
  let f : Fin 3 → Candidates K P := ![e,t,h]
  let inf : ℵ₀ ≤ K := aleph0_le_aleph _
  ⟨family (Subtype.val ∘ f),Packed.of_family inf _ (mk_lt_aleph0.le.trans inf)
    (fun i => (f i).property)⟩

theorem bundleIn (e t h : Candidates K P) (p : P) :
    (e.val ∈ᴮ (bundle e t h).val).atCond p ∧ (t.val ∈ᴮ (bundle e t h).val).atCond p ∧
    (h.val ∈ᴮ (bundle e t h).val).atCond p := by
  let f : Fin 3 → Candidates K P := ![e,t,h]
  have inside := fun i => family_entry (Subtype.val ∘ f) i p
  exact ⟨inside 0,inside 1,inside 2⟩

variable (R : Language.Matrix Slot)
theorem changeK (c : Catalogue Q T) (d : DecisionPattern T)
    (v : Ask ⊕ Reply → Obj (Visible T)) (p : Visible T)
    (hk : (v (.inl .k) =ᴮ BoolSet.domain (Visible T)).atCond p)
    (m : v (.inr .escape) = BoolSet.name (Visible T) (site K))
    (a : v (.inr .index) = BoolSet.record T)
    (t : Z) (h : Obj (Visible T)) (cert : run marker ∅ top.val (site K) t)
    (hc : (truth R (slots (BoolSet.record T) (v (.inl .x)) (v (.inl .x)) h)).atCond p)
    (u : (BoolSet.name (Visible T) ∅ ∈ᴮ v (.inr .witness)).atCond p)
    (s : (BoolSet.name (Visible T) t ∈ᴮ v (.inr .witness)).atCond p)
    (r : (h ∈ᴮ v (.inr .witness)).atCond p) :
    (truth (Shared.joint Q R (.inl .k) (.inr .escape) (.inr .index) (.inl .x)
      (.inl .y) (.inr .witness)) v).atCond p := by
  let w := Function.update v (.inl .k) (BoolSet.domain (Visible T))
  apply truth_subst _ (v := w)
  · apply BoolSet.jointAt R c d _ _ _ _ _ _ _ (by simp [w]) _ _ _ t h cert
    all_goals simp [w,m,a,hc,u,s,r]
  intro i
  by_cases e : i = .inl .k
  · subst i
    rw [show w (.inl .k) = _ from Function.update_self ..]
    exact eq_flip hk
  · rw [show w i = v i from Function.update_of_ne e ..]
    exact eq_refl _ _

def reply {X : Type 1} (m z a w : X) : Reply → X
  | .escape => m
  | .real => z
  | .index => a
  | .witness => w

def env (x : Ask → Candidates K P) (y : Reply → Candidates K P) :=
  Sum.elim (Subtype.val ∘ x) (Subtype.val ∘ y)

theorem bodyValue (Q : Queries) (cap : Collects K P)
    (x : Ask → Candidates K P) (y : Reply → Candidates K P) :
    truth (tau Q R).body (env x y) =
    (Ladder.main (x .o).val (x .s).val (x .k).val (x .u).val)ᶜ ⊔
    (Ladder.exitValue (x .s).val (y .escape).val ⊔
      (((y .real).val ⊆ᴮ (x .o).val) ⊓ ((y .real).val ∈ᴮ (x .collection).val)ᶜ) ⊓
        truth (Shared.joint Q R (.inl .k) (.inr .escape) (.inr .index) (.inl .x)
          (.inl .y) (.inr .witness)) (env x y)) := by
  rw [tau,Shared.matrix,truth_imp,truth_or,t_and,t_and,Ladder.guardValue _ _ _ _ _
    cap (x .o).property,Ladder.escapeValue,truth_sub,t_neg,t_mem]
  rfl

theorem response (c : Catalogue Q T) (pr : Properties T) (cov : Coverage R T) :
    Answered (Visible T) K (tau Q R) := by
  intro x p
  have cap := collectVisible pr
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  let o := (x .o).val
  let s := (x .s).val
  let k := (x .k).val
  let u := (x .u).val
  obtain ⟨q,l,g⟩ := Value.casesAt (Ladder.main o s k u) p
  rcases g with g|ng
  · by_cases ex : ∃ f : Candidates K (Visible T), ∃ r ≤ q, (Ladder.exitValue s f.val).atCond r
    · obtain ⟨f,r,d,h⟩ := ex
      refine ⟨r,d.trans l,fun _ => f,?_⟩
      rw [← env,bodyValue R _ cap]
      exact right_at (left_at h)
    have no : Ladder.NoExit s q := fun f m r d h => ex ⟨⟨f,m⟩,r,d,h⟩
    have ke := Ladder.normalize cap (levelsVisible pr) (x .s).property g no
    have eq : (k =ᴮ BoolSet.domain (Visible T)).atCond q :=
      eq_trans ke (eq_trans (eq_flip (BoolSet.nameOrd _ q)) (eq_flip (BoolSet.domainEq q)))
    obtain ⟨z,hz⟩ := Missing.newReal pr (x .collection)
    obtain ⟨r,b,h,hc⟩ := cov (x .x) q
    obtain ⟨t,sz,cert⟩ := BoolSet.mark
    let emp : Candidates K (Visible T) := ⟨_,BoolSet.packed inf (smallEmpty inf)⟩
    let tr : Candidates K (Visible T) := ⟨_,BoolSet.packed inf sz⟩
    let m : Candidates K (Visible T) := ⟨_,BoolSet.packed inf (siteSmall inf)⟩
    let a : Candidates K (Visible T) := ⟨_,BoolSet.recordPacked T⟩
    let y := reply m z a (bundle emp tr h)
    refine ⟨r,b.trans l,y,?_⟩
    rw [← env,bodyValue R _ cap]
    apply right_at
    apply right_at
    have inside := bundleIn emp tr h r
    refine ⟨⟨?_,(hz r).2⟩,changeK R c pr.2.2.2.2.2 _ _ (Value.down _ b eq) rfl rfl t
      h.val cert hc inside.1 inside.2.1 inside.2.2⟩
    change (z.val ⊆ᴮ o).atCond r
    have sub := (hz r).1
    rw [bSet.subset_unfold',all_at] at sub ⊢
    intro i
    apply (imp_at ..).mpr
    intro w d v
    exact mem_subst (eq_refl _ _) (eq_flip (Value.down _ (d.trans b) g.1))
      ((imp_at ..).mp (sub i) w d v)
  · refine ⟨q,l,fun _ => x .k,?_⟩
    rw [← env,bodyValue R _ cap]
    exact left_at ng

theorem overH (c : Catalogue Q T) (pr : Properties T) (cov : Coverage R T) :
    truth (tau Q R).relative (fun _ => SmallName.domain K (Visible T)) = ⊤ :=
  relative (aleph0_le_aleph _) (collectVisible pr) (response R c pr cov)

end Singular.Transfer
end
