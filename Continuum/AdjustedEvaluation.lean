import Continuum.ExactAdjustment

/-! # Eliminating the chosen ordinal presentation on the adjusted domain -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays.Eval
open Value Language Source BooleanTest BooleanTest.Presented
open BooleanTest.Eval (orderName along injection injection_at presentation presentation_at active edge)
variable {P : Type} [Preorder P] {p q : P}
def coloring (c : Domain → Mu → Value P) : Value P :=
  (⨅ a, ⨆ v, c a v) ⊓
    (⨅ a, ⨅ v, ⨅ w, (c a v ⊓ c a w)ᶜ ⊔ Value.const P (v = w))

theorem coloring_at (c : Domain → Mu → Value P) :
    (coloring c).atCond p ↔ FunctionAt c p := by
  simp only [coloring,inf_at,all_at,imp_at,and_imp,Value.const]
  exact ⟨fun ⟨h,g⟩ => ⟨h,fun q l i j k => g i j k q l⟩,
    fun h => ⟨h.total,fun i j k q l => h.single q l i j k⟩⟩

variable (t : ℕ → Value P) (low : Domain → Domain → Domain → Value P)
  (c : Domain → Mu → Value P)

def embedding (v : Mu) (f : ℕ → Domain → Value P) : Value P :=
  (⨅ a, (BooleanTest.Eval.active t a)ᶜ ⊔ ⨆ i, f a i) ⊓
    ((⨅ a, ⨅ i, (f a i)ᶜ ⊔ c i v) ⊓
      (injection f ⊓
        ⨅ a, ⨅ b, ⨅ d, ⨅ i, ⨅ j, ⨅ k,
          (edge t a b d ⊓ (f a i ⊓ (f b j ⊓ f d k)))ᶜ ⊔ low i j k))

theorem embedding_at {u : Seq} {F : PermutationAt p} (h : Reads F u t) (l : q ≤ p) :
    (∃ v f, (embedding t low c v f).atCond q) ↔ CopyName u F low c q := by
  simp only [embedding,inf_at,all_at,imp_at,injection_at,and_imp]
  constructor
  · rintro ⟨v,f,total,same,inj,link⟩
    refine ⟨v,f,?_,same,inj,?_⟩
    · exact fun a r rq m => total a r rq ((live_iff h (rq.trans l) _).mp m)
    · exact fun a b d i j k r rq m =>
        link a b d i j k r rq ((linked_iff h (rq.trans l) _ _ _).mp m)
  · rintro ⟨v,f,total,same,inj,link⟩
    refine ⟨v,f,?_,same,inj,?_⟩
    · exact fun a r rq m => total a r rq ((live_iff h (rq.trans l) _).mpr m)
    · exact fun a b d i j k r rq m =>
        link a b d i j k r rq ((linked_iff h (rq.trans l) _ _ _).mpr m)

def avoids : Value P := (⨆ v, ⨆ f, embedding t low c v f)ᶜ

theorem avoids_at {u : Seq} {F : PermutationAt p} (h : Reads F u t) (l : q ≤ p) :
    (avoids t low c).atCond q ↔ ∀ s ≤ q, ¬ CopyName u F low c s := by
  constructor
  · intro m s sq copy
    obtain ⟨v,f,e⟩ := (embedding_at _ _ _ h (sq.trans l)).mpr copy
    apply m s sq
    exact le_cone.mp (le_iSup_of_le v (le_iSup_of_le f (le_cone.mpr e)))
  · intro no s sq m
    obtain ⟨r,rs,v,d⟩ := (some_at ..).mp m s le_rfl
    obtain ⟨a,ar,f,e⟩ := (some_at ..).mp d r le_rfl
    exact no a (ar.trans (rs.trans sq))
      ((embedding_at _ _ _ h (ar.trans (rs.trans (sq.trans l)))).mp ⟨v,f,e⟩)

def witness (i : Mu) (x : Domain → Real P) (t : ℕ → Value P) (g : ℕ → ℕ → Value P) :
    Value P :=
  presentation (Tags.rep i) t g ⊓
    ⨅ δ, ⨆ c, coloring c ⊓ avoids t (edgesAt x δ) c

theorem witness_at (i : Mu) (x : Domain → Real P) :
    (∃ t g, (witness i x t g).atCond p) ↔ WitnessAt i x p := by
  constructor
  · rintro ⟨t,g,h,m⟩
    obtain ⟨F,_,read⟩ := (presentation_at ..).mp h
    refine ⟨F,fun δ q l => ?_⟩
    obtain ⟨r,rq,c,d,f⟩ := (some_at ..).mp ((all_at ..).mp m δ) q l
    exact ⟨r,rq,c,(coloring_at _).mp d,(avoids_at _ _ _ read (rq.trans l)).mp f⟩
  · rintro ⟨F,avoid⟩
    have read := reads_induced F (Tags.rep i)
    refine ⟨_,F.graph,(presentation_at ..).mpr ⟨F,rfl,read⟩,(all_at ..).mpr ?_⟩
    intro δ
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,rq,c,d,f⟩ := avoid δ q l
    exact ⟨r,rq,c,(coloring_at _).mpr d,(avoids_at _ _ _ read (rq.trans l)).mpr f⟩

def test (P : Type) [Preorder P] (i : Mu) : Value P :=
  ⨆ x, ⨆ t, ⨆ g, witness i x t g

theorem test_at (i : Mu) :
    (test P i).atCond p ↔ SmallName.dense p (fun q => ∃ x, WitnessAt i x q) := by
  constructor
  · intro a q l
    obtain ⟨r,rq,x,h⟩ := (some_at ..).mp a q l
    obtain ⟨s,sr,t,m⟩ := (some_at ..).mp h r le_rfl
    obtain ⟨u,us,g,b⟩ := (some_at ..).mp m s le_rfl
    exact ⟨u,us.trans (sr.trans rq),x,(witness_at ..).mp ⟨t,g,b⟩⟩
  · intro a
    apply Value.regular
    intro q l
    obtain ⟨r,rq,x,h⟩ := a q l
    obtain ⟨t,g,m⟩ := (witness_at ..).mpr h
    exact ⟨r,rq,le_cone.mp (le_iSup_of_le x
      (le_iSup_of_le t (le_iSup_of_le g (le_cone.mpr m))))⟩

def ordinalTest (P : Type) [Preorder P] (i : Mu) : Value P :=
  ⨆ x : Domain → Real P, ⨆ t, ⨆ g, orderName i t g ⊓
    ⨅ δ, ⨆ c, coloring c ⊓ avoids t (edgesAt x δ) c

theorem remove_rep (P : Type) [Preorder P] (i : Mu) :
    ordinalTest P i = test P i := by
  obtain ⟨e,h⟩ := Tags.represents i
  unfold ordinalTest test witness
  refine iSup_congr fun x => iSup_congr fun t => ?_
  apply le_antisymm
  · apply iSup_le
    intro g
    rw [along e h g]
    exact le_iSup_of_le (fun a b => g a (e b)) le_rfl
  · apply iSup_le
    intro g
    apply le_iSup_of_le (fun a b => g a (e.symm b))
    rw [along e h]
    simp only [e.symm_apply_apply,le_refl]

theorem ordinal_eq (P : Type) [Preorder P] (i : Mu) : ordinalTest P i = Arrays.test P i := by
  rw [remove_rep]
  exact Value.ext fun _ => (test_at _).trans Arrays.test_at.symm

end Continuum.Preparation.Batch.Arrays.Eval
end
