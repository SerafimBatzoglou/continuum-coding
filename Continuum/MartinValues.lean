module

public import Continuum.OrdinalTest

/-! # A named directed set meeting the κ demands forces a positive test -/

@[expose] public section
noncomputable section
namespace Continuum.Limits
open Cardinal Set Value BooleanTest

variable {P : Type} [Preorder P] {p : P} {R : Type} [PartialOrder R]

structure MeetsAt {I : Type} (p : P) (D : I → Set R) (F : R → Value P) : Prop where
  directed : ∀ q ≤ p, ∀ a b, (F a).atCond q → (F b).atCond q →
    ∃ r ≤ q, ∃ c, c ≤ a ∧ c ≤ b ∧ (F c).atCond r
  meet : ∀ q ≤ p, ∀ i, ∃ r ≤ q, ∃ c ∈ D i, (F c).atCond r

variable {L : Set Kappa → RealCode} {F : Q L → Value P}

def columnsOf (F : Q L → Value P) (a : Kappa) : Real P :=
  fun m k => ⨆ s : {q : Q L // q.bit a (Cantor.pair m k)}, F s.val

theorem MeetsAt.column (h : MeetsAt p (demand L) F) {x y z : Kappa} (d : Distinct x y z)
    (m : ℕ) (q : P) (l : q ≤ p) :
    (columns (columnsOf F x) (columnsOf F y) (columnsOf F z) m).atCond q ↔
      m ∈ L {x,y,z} := by
  let s : Set Kappa := {x,y,z}
  have sz : s.ncard = 3 := ncard_eq_three.mpr ⟨x,y,z,d.1,d.2.1,d.2.2,rfl⟩
  rw [columns,all_at]
  constructor
  · intro col
    by_contra no
    obtain ⟨r,lr,a,t,fa⟩ := h.meet q l (x,y,z,m,0)
    obtain ⟨u,k,b,bx,by',bz⟩ := (some_at ..).mp (col a.len) r lr
    obtain ⟨v,f,A,g⟩ := (some_at ..).mp bx u le_rfl
    obtain ⟨w,fw,B,j⟩ := (some_at ..).mp by' v f
    obtain ⟨o,ow,C,e⟩ := (some_at ..).mp bz w (fw.trans f)
    have ov := ow.trans fw
    have or' := ov.trans (f.trans k)
    have op := or'.trans (lr.trans l)
    obtain ⟨o₁,d₁,t₁,u₁,v₁,h₁⟩ := h.directed o op a A.val (Value.down _ or' fa) (Value.down _ ov g)
    obtain ⟨o₂,d₂,t₂,u₂,v₂,h₂⟩ := h.directed o₁ (d₁.trans op) t₁ B.val h₁
      (Value.down _ (d₁.trans ow) j)
    obtain ⟨_,_,t₃,u₃,v₃,_⟩ := h.directed o₂ (d₂.trans (d₁.trans op)) t₂ C.val h₂
      (Value.down _ (d₂.trans d₁) e)
    apply (t.2.2 sz).2 no t₃ (u₃.trans (u₂.trans u₁)) b.val b.property
    intro a ha
    simp only [mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · exact Q.keeps (u₃.trans (u₂.trans v₁)) A.property
    · exact Q.keeps (u₃.trans v₂) B.property
    · exact Q.keeps v₃ C.property
  · intro yes cut
    apply (some_at ..).mpr
    intro r k
    obtain ⟨u,v,a,t,fa⟩ := h.meet r (k.trans l) (x,y,z,m,cut)
    obtain ⟨b,w,hit⟩ := (t.2.2 sz).1 yes
    have read (i : Kappa) (mbr : i ∈ s) : (columnsOf F i m b).atCond u :=
      (some_at ..).mpr fun o d => ⟨o,le_rfl,⟨a,hit i mbr⟩,Value.down _ d fa⟩
    exact ⟨u,v,⟨b,w⟩,read x (by simp [s]),read y (by simp [s]),read z (by simp [s])⟩

theorem local_code {r : RealCode} {i : Mu} (code : Test.Codes r i) {y : ℕ → Value P}
    (eq : ∀ m q, q ≤ p → ((y m).atCond q ↔ m ∈ r)) : CodesAt y i p := by
  obtain ⟨f,a,b,d,e⟩ := ground_codes code p
  exact ⟨f,a,b,fun _ q l => (eq _ q l).trans (d _ q l),
    fun _ _ q l => (eq _ q l).trans (e _ _ q l)⟩

variable {z : Kappa → Mu → Mu} {i : Mu}

theorem meets_positive (inj : Function.Injective z) (small : Few z)
    {F : Q (single z i) → Value P} (h : MeetsAt p (demand (single z i)) F) :
    (Eval.ordinalTest P i).atCond p := by
  rw [Eval.remove_rep,Eval.test_at]
  intro q l
  let x := columnsOf F
  obtain ⟨e,eq⟩ := (Presented.presents_iff _ _).mp (Tags.represents i)
  refine ⟨q,le_rfl,x,PermutationAt.constant q e,?_⟩
  intro δ r k
  obtain ⟨c,pref⟩ := colors z small δ
  refine ⟨r,le_rfl,fun a v => Value.const _ (c a = v),⟨?_,?_⟩,?_⟩
  · exact fun a => (some_at ..).mpr fun s _ => ⟨s,le_rfl,c a,rfl⟩
  · exact fun a v w s _ m n => (show c a = v from m).symm.trans n
  intro s u bad
  have mono := NamedCopy.constant bad
  rw [eq] at mono
  let _ : Nonempty (Hub (spine (Tags.rep i)).Point) := ⟨.c⟩
  have copy := possible_copy mono
  refine excludes_mono (Tags.properG i) (Tags.avoid (Tags.represents i)) pref ?_ copy
  rintro a b w d together ⟨v,g,lo⟩
  by_contra no
  obtain ⟨ν,_,split,code⟩ := Labels.nonfree_label (fun _ => i) z inj rfl rfl rfl d no
  apply split
  apply together
  by_contra! lt
  apply lo v le_rfl
  intro t a'
  refine ⟨t,le_rfl,ν,lt,local_code (Labels.real_codes ν) ?_⟩
  intro m y j
  rw [← code]
  exact h.column d m y (j.trans (a'.trans (g.trans (u.trans (k.trans l)))))


theorem force_single (inj : Function.Injective z) (small : Few z) (i : Mu) :
    #(Q (single z i)) ≤ ℵ_ 2 ∧ Knaster (Q (single z i)) ∧
    Eval.ordinalTest (Q (single z i)) i = ⊤ := by
  obtain ⟨sz,kn,w⟩ := BooleanTest.single_tag inj small i
  rw [Eval.remove_rep]
  exact ⟨sz,kn,top_unique fun _ _ => (Eval.test_at i).mpr fun q _ => ⟨q,le_rfl,_,w.named q⟩⟩

theorem family (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    ∃ f : Kappa → Mu → Mu, Function.Injective f ∧ Few f := by
  have big : #Kappa ≤ #(Mu → Mu) := by
    rw [mk_arrow,lift_id,show #Mu = ℵ₁ from mk_ord_toType _,
      show #Kappa = ℵ_ 2 from mk_ord_toType _,← succ_mu]
    exact (Order.succ_le_iff.mpr (Cardinal.cantor _)).trans
      (power_le_power_right (show (2 : Cardinal.{0}) ≤ ℵ₁ by simpa using ((show ((2 : ℕ) : Cardinal.{0}) < ℵ₀ from natCast_lt_aleph0).trans aleph0_lt_aleph_one).le))
  obtain ⟨f⟩ := (le_def _ _).mp big
  exact ⟨f,f.injective,few_ch f ch⟩

theorem stays_ccc (ccc : CCC P) (L : Set Kappa → RealCode) :
    PreservesCC ℵ₁ P (Q L) := by
  apply PreservesCC.product regular_mu
  intro f
  have kn : PairKnaster ℵ₁ (Q L) := Q.pairKnaster
  have k := kn.product_cc (ChainCondition.ccc_iff.mpr ccc)
  obtain ⟨i,j,n,q,l,r⟩ := k (fun i => (f i).swap)
  exact ⟨i,j,n,q.swap,⟨l.2,l.1⟩,⟨r.2,r.1⟩⟩

/-- A specific violation of MA at κ in the extension. The task list
and the ccc poset are ground objects. The filter could be new. -/
theorem forced_obstruction (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (ccc : CCC P)
    {B : Set Mu} (proper : B ≠ Set.univ)
    (exactB : ∀ j, Eval.ordinalTest P j = Value.const P (j ∈ B)) :
    ∃ L : Set Kappa → RealCode, #(Q L) ≤ ℵ_ 2 ∧ Knaster (Q L) ∧ PreservesCC ℵ₁ P (Q L) ∧
      #Task ≤ ℵ_ 2 ∧ (∀ t a, ∃ b ≤ a, b ∈ demand L t) ∧
      ∀ p : P, ∀ F, ¬ MeetsAt p (demand L) F := by
  obtain ⟨f,inj,small⟩ := family ch
  obtain ⟨j,m⟩ : ∃ j, j ∉ B := by_contra fun no => proper (eq_univ_of_forall fun i =>
    by_contra fun h => no ⟨i,h⟩)
  refine ⟨single f j,forcing_size _,knaster _,stays_ccc ccc _,task_bound,dense _,?_⟩
  intro p F h
  have e := meets_positive inj small h
  rw [exactB] at e
  exact m e

theorem requested_proper (a : Set (FiniteHeight.Points 1)) :
    Preparation.requested a ≠ Set.univ := by
  obtain ⟨l⟩ := Index.nonempty (FiniteHeight.Tower.inf 1)
  let b := FiniteHeight.Tower.digit a l
  intro h
  have m := Preparation.requested_iff a (FiniteHeight.Tower.tag (l,!b))
  rw [h] at m
  obtain ⟨k,e⟩ := m.mp (mem_univ _)
  obtain ⟨rfl,d⟩ := Prod.mk.inj (FiniteHeight.Tower.tag.injective e)
  change b = !b at d
  exact (show ∀ t : Bool, t ≠ !t by intro t; cases t <;> simp) b d


end Continuum.Limits
end
