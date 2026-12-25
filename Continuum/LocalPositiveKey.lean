import Continuum.PrefixNames

/-! # Recovering a forbidden ground copy from a proposed monochromatic embedding -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V : Type} [Preorder P] [Preorder R] {p q : P}
  {a : A (V × Mu)} {s : Set V} {z w : V → Mu → Mu}
  {x y u : V}

variable {m : ℕ} {t : Rows m P} {π : Projection P (A Data)} {v : Vertices} {i j : Mu}

open SmallName Test Language Source Presentation Presented


variable {δ : Mu} {g : Domain → Vertices} {X : Domain → Real P}

theorem nonfree (f : V → Mu) (inj : InjOn z {x,y,u}) (dist : Distinct x y u)
    (a : f x = i) (b : f y = i) (c : f u = i) (no : ¬ Free (Tags.G i) z x y u) :
    ∃ ν, ¬ (z x ν = z y ν ∧ z x ν = z u ν) ∧ Labels.label f z {x,y,u} = Labels.real ν := by
  let s := ({x,y,u} : Set V)
  let X : s := ⟨x,by simp [s]⟩
  let Y : s := ⟨y,by simp [s]⟩
  let U : s := ⟨u,by simp [s]⟩
  have ds : Distinct X Y U := ⟨fun e => dist.1 (congrArg Subtype.val e),
    fun e => dist.2.1 (congrArg Subtype.val e),fun e => dist.2.2 (congrArg Subtype.val e)⟩
  have j : Function.Injective (fun v : s => z v.val) :=
    fun a b h => Subtype.ext (inj a.property b.property h)
  obtain ⟨ν,_,p,q⟩ := Labels.nonfree_label (fun v : s => f v.val) _ j a b c ds no
  exact ⟨ν,p,(triple_label f z X.property Y.property U.property).symm.trans q⟩

theorem positive (b : Basis P m 0) (π : Projection P (A Data)) {g : Domain ↪ Vertices}
    {u : Vertices → Mu} (tagged : ∀ v, u (g v) = i)
    {a : Value P} (h : a.atCond p)
    (display : ∀ q, a.atCond q → ∀ b c d, Distinct b c d → ∀ n,
      (columns (X b) (X c) (X d) n).atCond q ↔
        (localLabels u {g b,g c,g d} n).atCond (π.proj q)) :
    WitnessAt i X p := by
  obtain ⟨r,eq⟩ := (Presented.presents_iff _ _).mp (Tags.represents i)
  refine ⟨PermutationAt.constant p r,?_⟩
  intro δ q l
  obtain ⟨c,t,matchColor⟩ := paint π b g q δ
  refine ⟨q,le_rfl,c,t,?_⟩
  rintro s k ⟨v,f,total,same,inj,edge⟩
  let D := word (Tags.rep i) r
  have full : ∀ x, (⨆ j, f (serial D x) j).atCond s := by
    intro x
    apply total _ s le_rfl
    intro e he
    obtain rfl := PermutationAt.constant_unique he
    exact ⟨x,rfl⟩
  let _ : Nonempty (Source.V D) := ⟨Hub.c⟩
  obtain ⟨d,F,hits⟩ := decide_over π _ full
  have fi : Function.Injective F := by
    intro x y e
    obtain ⟨o,h,_,hx,hy,_⟩ := hits x y y
    exact Source.injective _ ((inj _ _ _ _ o h hx hy).mpr e)
  obtain ⟨z,iz,mz⟩ := complete d (countable_range (g ∘ F))
  have avoid : ¬ Copy (pattern D) (Tags.G i) := by
    unfold D
    rw [eq]
    exact Tags.avoid (Tags.represents i)
  apply avoid
  apply copy_at_first_split (z := z ∘ g) (Tags.properG i)
  refine ⟨F,fi,?_⟩
  intro x y w E
  obtain ⟨o,e,d₁,hx,hy,hw⟩ := hits x y w
  have lo := edge _ _ _ _ _ _ o e (by
    intro f hf
    obtain rfl := PermutationAt.constant_unique hf
    exact (edge_iff _ _ _ _).mp ⟨_,_,_,rfl,rfl,rfl,E⟩) hx hy hw
  have dist : Distinct (F x) (F y) (F w) :=
    ⟨fi.ne E.1.1,fi.ne E.1.2.1,fi.ne E.1.2.2⟩
  have dg : Distinct (g (F x)) (g (F y)) (g (F w)) :=
    ⟨g.injective.ne dist.1,g.injective.ne dist.2.1,g.injective.ne dist.2.2⟩
  have it : InjOn z {g (F x),g (F y),g (F w)} := by
    refine iz.mono ?_
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨w,rfl⟩⟩
  by_contra no
  obtain ⟨ν,split,val⟩ := nonfree u it dg (tagged _) (tagged _) (tagged _) no
  obtain ⟨s',ll,hs⟩ := value u dg mz it
  obtain ⟨r',e',m'⟩ := π.lift o s' (ll.trans d₁)
  have lt : ν < δ := by
    apply localLow (Labels.real_codes ν) _ (Value.down _ e' lo)
    intro v j n
    rw [display _ (a.down (j.trans (e'.trans (e.trans (k.trans l)))) h) _ _ _ dist n,← val]
    exact hs _ ((π.mono j).trans m') _
  have cx := same _ _ o e hx
  exact split ⟨congrFun (matchColor _ _ _ _ cx (same _ _ _ e hy) z (mz.weaken d₁)) ⟨ν,lt⟩,
    congrFun (matchColor _ _ _ _ cx (same _ _ _ e hw) z (mz.weaken d₁)) ⟨ν,lt⟩⟩

end Continuum.Preparation.Batch.Arrays
end
