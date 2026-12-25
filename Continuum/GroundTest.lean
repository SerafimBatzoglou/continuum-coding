module

public import Continuum.TestValues
public import Continuum.Uniform

/-! # Ground witnesses and the two-valued interpretation of the Boolean test -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open Set Test Value

variable {P : Type} [Preorder P]

def groundReal (P : Type) [Preorder P] (x : ColumnReal) : Real P :=
  fun m n => Value.const _ ((m,n) ∈ x)

theorem ground_columns (x y z : ColumnReal) :
    columns (groundReal P x) (groundReal P y) (groundReal P z) =
      fun m => Value.const P (m ∈ B x y z) := by
  funext m
  apply Value.ext
  intro p
  rw [columns,all_at]
  constructor
  · intro h
    apply infinite_of_forall_exists_gt
    intro n
    obtain ⟨_,_,k,u⟩ := (some_at ..).mp (h (n+1)) p le_rfl
    exact ⟨k.val,u,k.property⟩
  · intro h n
    obtain ⟨k,u,l⟩ := Infinite.exists_notMem_finite
      (show {k | (m,k) ∈ x ∧ (m,k) ∈ y ∧ (m,k) ∈ z}.Infinite from h)
      (Finset.range n).finite_toSet
    have le : n ≤ k := by simpa using l
    exact (some_at ..).mpr fun q _ => ⟨q,le_rfl,⟨k,le⟩,u⟩

/-- Existing positive witnesses survive arbitrary forcing at the fixed
indices. No chain condition is needed to exclude a new countable copy. -/
theorem old_witness {i : Mu} (h : E i) :
    ∃ x : Kappa → ColumnReal, Witness i (groundReal P ∘ x) := by
  obtain ⟨t,x,ht,a⟩ := h
  refine ⟨x,t,ht,fun δ => ?_⟩
  obtain ⟨c,no⟩ := a δ
  refine ⟨c,fun p bad => ?_⟩
  let _ : Nonempty (Hub (spine t).Point) := ⟨.c⟩
  obtain ⟨f,inj,col,e⟩ := possible_copy bad
  refine no ⟨f,inj,col,?_⟩
  intro u v w m
  obtain ⟨q,_,g⟩ := e u v w m
  simp only [edges,Function.comp_apply,ground_columns] at g
  rintro ⟨j,l,code⟩
  exact l.not_gt (low_lt code g)

theorem old_positive {i : Mu} (h : E i) : Eval.test P i = ⊤ := by
  obtain ⟨x,w⟩ := old_witness (P := P) h
  exact top_unique fun _ _ => (Eval.test_at _).mpr fun q _ => ⟨q,le_rfl,_,w.named q⟩


/- The two-valued case of the name interpretation. -/
namespace Truth

theorem join {I : Type} (g : I → Value Unit) :
    (⨆ i, g i).atCond () ↔ ∃ i, (g i).atCond () :=
  (some_at ..).trans ⟨fun h => (h () le_rfl).choose_spec.2,
    fun h _ _ => ⟨(),le_rfl,h⟩⟩

theorem dense (g : Unit → Prop) : (Value.close g).atCond () ↔ g () :=
  ⟨fun h => (h () le_rfl).choose_spec.2,fun m _ _ => ⟨(),le_rfl,m⟩⟩

theorem neg (x : Value Unit) : (xᶜ).atCond () ↔ ¬ x.atCond () :=
  ⟨fun h => h () le_rfl,fun h _ _ => h⟩

def set (x : Real Unit) : ColumnReal := {a | (x a.1 a.2).atCond ()}

theorem real_eq (x : Real Unit) : groundReal Unit (set x) = x := by
  funext m n
  exact Value.ext fun _ => Iff.rfl

theorem code_iff (r : RealCode) (i : Mu) :
    CodesAt (fun m => Value.const Unit (m ∈ r)) i () ↔ Codes r i := by
  refine ⟨?_,fun h => ground_codes h _⟩
  rintro ⟨f,t,inj,dom,rel⟩
  choose g hg using fun a => (join _).mp (t a)
  have eq (x a) : (f x a).atCond () ↔ g x = a :=
    ⟨fun m => (inj _ _ _ _ () le_rfl (hg x) m).mp rfl,fun e => e ▸ hg x⟩
  refine ⟨⟨g,fun x y e => (inj _ _ _ _ () le_rfl (hg x) (hg y)).mpr e⟩,?_,?_⟩
  · intro a
    exact (dom _ () le_rfl).trans ((join _).trans (exists_congr fun x => eq x a))
  · intro a b
    apply (rel _ _ () le_rfl).trans
    simp only [join,inf_at,eq,Value.const]
    rfl

theorem low_iff (r : RealCode) (δ : Mu) :
    (low (fun m => Value.const Unit (m ∈ r)) δ).atCond () ↔ Low r δ := by
  simp only [low,neg,dense,code_iff,Low]

theorem edges_iff (x : Kappa → Real Unit) (δ : Mu) (a b c : Kappa) :
    (edges x δ a b c).atCond () ↔ lowEdges (set ∘ x) δ a b c := by
  unfold edges
  rw [← real_eq (x a),← real_eq (x b),← real_eq (x c),ground_columns,low_iff]
  rfl

end Truth



namespace Truth
open Language Source Presented

theorem lift_copy {F : PermutationAt ()} {u : Seq} {e : Equiv.Perm ℕ} (he : F.Traces () e)
    {x : Kappa → Real Unit} {δ : Mu} {c : Kappa → Mu → Value Unit}
    {v : Kappa → Mu} (colors : ∀ a, (c a (v a)).atCond ())
    (copy : MonoCopy (pattern (word u e)) (lowEdges (set ∘ x) δ) v) :
    NamedCopy u F (edges x δ) c () := by
  let t := word u e
  obtain ⟨f,inj,same,link⟩ := copy
  let g (a : ℕ) (i : Kappa) := Value.const Unit (∃ y, serial t y = a ∧ f y = i)
  refine ⟨v (f .c),g,?_,?_,?_,?_⟩
  · intro a q _ active
    obtain ⟨y,h⟩ := active e he
    exact (join _).mpr ⟨f y,y,h,rfl⟩
  · rintro a i q _ ⟨y,_,rfl⟩
    rw [same .c y]
    exact colors _
  · rintro a b i j q _ ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩
    exact (Source.injective t).eq_iff.trans inj.eq_iff.symm
  · rintro a b d i j k q _ m ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩ ⟨w,rfl,rfl⟩
    obtain ⟨a,b,w',h₁,h₂,h₃,h⟩ := (edge_iff t _ _ _).mpr (m e he)
    obtain rfl := Source.injective t h₁
    obtain rfl := Source.injective t h₂
    obtain rfl := Source.injective t h₃
    exact (edges_iff ..).mpr (link _ _ _ h)

theorem test_iff (i : Mu) : (Eval.test Unit i).atCond () ↔ Test.E i := by
  constructor
  · intro hit
    obtain ⟨_,_,x,F,avoid⟩ := (Eval.test_at _).mp hit () le_rfl
    obtain ⟨e,he⟩ := F.trace (le_refl ())
    refine ⟨_,set ∘ x,(presents_iff i _).mpr ⟨e,rfl⟩,fun δ => ?_⟩
    obtain ⟨_,_,c,m,no⟩ := avoid δ () le_rfl
    choose v hv using fun a => (join _).mp (m.1 a)
    exact ⟨v,fun bad => no () le_rfl (lift_copy he hv bad)⟩
  · intro h
    rw [old_positive h]
    trivial

open Language.TestFormula Hereditary Assembly Cardinal in
theorem formula_iff {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) (i : Mu) :
    (Eval.test Unit i).atCond () ↔
      uniform.inClass (Existential.embed hχ ∘ bitArgs M K (atMu i).val) :=
  (test_iff i).trans (uniform_iff hχ i).symm

end Truth


end Continuum.BooleanTest
end
