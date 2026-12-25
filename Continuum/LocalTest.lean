import Continuum.ExactFormula

/-! # Locality of the entire omission test under a surjective complete homomorphism -/

noncomputable section
namespace Continuum.BooleanTest
open Cardinal Value Set SmallName Test Eval Iteration.Final
variable {P R I J K : Type} [Preorder P] [Preorder R] {F : Map P R}

theorem const_map (F : Map P R) (p : Prop) : F (Value.const P p) = Value.const R p := by
  by_cases h : p
  · rw [show Value.const P p = ⊤ from top_unique fun _ _ => h,map_top]
    exact (top_unique fun _ _ => h).symm
  · rw [show Value.const P p = ⊥ from bot_unique fun _ => h,map_bot]
    exact (bot_unique fun _ => h).symm

theorem lit_map (F : Map P R) (x : Value P) (b : Bool) :
    F (lit x b) = lit (F x) b := by cases b <;> simp [lit,map_compl']

theorem map_binary (sur : Function.Surjective F) (g : (I → J → Value R) → Value R) :
    (⨆ f : I → J → Value P, g (fun i j => F (f i j))) = ⨆ f, g f := by
  let h (f : I → J → Value P) := fun i j => F (f i j)
  have onto : Function.Surjective h := by
    intro v
    choose a ha using fun i j => sur (v i j)
    exact ⟨a,funext fun i => funext fun j => ha i j⟩
  exact onto.iSup_comp g

theorem code_map (F : Map P R) (r : ℕ → Value P) (i : Mu) (f : Domain i → ℕ → Value P) :
    F (Full.code r i f) = Full.code (F ∘ r) i (fun x y => F (f x y)) := by
  simp only [Full.code,injection,reads,map_iInf,map_iSup,map_inf,map_sup,map_compl',
    const_map,lit_map,Function.comp_apply]

theorem low_map [Nonempty P] [Nonempty R] (sur : Function.Surjective F)
    (r : ℕ → Value P) (δ : Mu) : F (low r δ) = low (F ∘ r) δ := by
  rw [low,low,← Full.high_iff,← Full.high_iff,map_compl']
  simp only [Full.above,Coordinates.binary_eq,map_iSup,code_map]
  exact congrArg (fun t : Value R => tᶜ) (iSup_congr fun i => iSup_congr fun _ =>
    map_binary sur (Full.code (F ∘ r) i))

theorem edge_map [Nonempty P] [Nonempty R] (sur : Function.Surjective F)
    (x : Kappa → Real P) (δ : Mu) (a b c : Kappa) :
    F (edges x δ a b c) = edges (fun i => Map.real F (x i)) δ a b c := by
  rw [edges,edges,Map.columns_eq,low_map sur]



theorem embedding_map [Nonempty P] [Nonempty R] (sur : Function.Surjective F)
    (x : Kappa → Real P) (δ : Mu) (t : ℕ → Value P) (c : Kappa → Mu → Value P)
    (v : Mu) (f : ℕ → Kappa → Value P) :
    F (embedding t (edges x δ) c v f) =
      embedding (F ∘ t) (edges (fun i => Map.real F (x i)) δ)
        (fun a b => F (c a b)) v (fun a b => F (f a b)) := by
  simp only [embedding,active,edge,evaluate,injection,map_iInf,map_iSup,map_inf,map_sup,
    map_compl',const_map,lit_map,Function.comp_apply,edge_map sur]

theorem avoids_map [Nonempty P] [Nonempty R] (sur : Function.Surjective F)
    (x : Kappa → Real P) (δ : Mu) (t : ℕ → Value P) (c : Kappa → Mu → Value P) :
    F (avoids t (edges x δ) c) =
      avoids (F ∘ t) (edges (fun i => Map.real F (x i)) δ) (fun a b => F (c a b)) := by
  simp only [avoids,map_compl',map_iSup,embedding_map sur]
  exact congrArg (fun z : Value R => zᶜ) (iSup_congr fun v => map_binary sur
    (embedding (F ∘ t) (edges (fun i => Map.real F (x i)) δ) (fun a b => F (c a b)) v))

theorem witness_map [Nonempty P] [Nonempty R] (sur : Function.Surjective F)
    (i : Mu) (x : Kappa → Real P) (t : ℕ → Value P) (g : ℕ → ℕ → Value P) :
    F (witness i x t g) =
      witness i (fun a => Map.real F (x a)) (F ∘ t) (fun a b => F (g a b)) := by
  have col (c : Kappa → Mu → Value P) :
      F (coloring c) = coloring (fun a b => F (c a b)) := by
    simp only [coloring,map_iInf,map_iSup,map_inf,map_sup,map_compl',const_map]
  have pres : F (presentation (Tags.rep i) t g) =
      presentation (Tags.rep i) (F ∘ t) (fun a b => F (g a b)) := by
    simp only [presentation,injection,map_iInf,map_iSup,map_inf,map_sup,map_compl',
      const_map,lit_map,Function.comp_apply]
  rw [witness,witness,map_inf,pres,map_iInf]
  refine congrArg (fun z => _ ⊓ z) (iInf_congr ?_)
  intro δ
  simp only [map_iSup,map_inf,col,avoids_map sur]
  exact map_binary sur (fun c => coloring c ⊓
    avoids (F ∘ t) (edges (fun i => Map.real F (x i)) δ) c)



theorem ordinalTest_map [Nonempty P] [Nonempty R] (sur : Function.Surjective F)
    (i : Mu) : F (ordinalTest P i) = ordinalTest R i := by
  rw [remove_rep,remove_rep]
  let a (x : Kappa → Real P) (j : Kappa) := Map.real F (x j)
  let b (t : ℕ → Value P) := F ∘ t
  have onto : Function.Surjective a := by
    intro y
    choose x h using fun j k l => sur (y j k l)
    exact ⟨x,funext fun j => funext fun k => funext fun l => h j k l⟩
  have bits : Function.Surjective b := by
    intro z
    choose t h using fun i => sur (z i)
    exact ⟨t,funext h⟩
  simp only [test,map_iSup,witness_map sur]
  rw [← onto.iSup_comp (fun x => ⨆ t, ⨆ g, witness i x t g)]
  apply iSup_congr
  intro x
  rw [← bits.iSup_comp (fun t => ⨆ g, witness i (a x) t g)]
  exact iSup_congr fun t => map_binary sur (witness i (a x) (b t))

end Continuum.BooleanTest
end
