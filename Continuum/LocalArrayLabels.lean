import Continuum.ScheduledExtension

/-! # Computing labels using local row completions with no ground bound on the vertex set -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V : Type} [Preorder P] [Preorder R] {p q : P}
  {a : A (V × Mu)} {s : Set V} {z w : V → Mu → Mu}
  {x y u : V}

theorem complete (a : A (V × Mu)) (small : s.Countable) :
    ∃ z : V → Mu → Mu, InjOn z s ∧ a.Matches (Function.uncurry z) := by
  classical
  obtain ⟨f,h,g⟩ := completePrefix
    ((mk_le_aleph0_iff.mpr small.to_subtype).trans (aleph0_le_aleph 2))
    (fun t : s × Mu => a.val (t.1.val,t.2)) (a.small.image Prod.snd)
  let z (v : V) (i : Mu) := if m : v ∈ s then f ⟨v,m⟩ i else a.val (v,i)
  refine ⟨z,?_,?_⟩
  · intro v m y n e
    have eq : f ⟨v,m⟩ = f ⟨y,n⟩ := by
      funext i
      simpa only [z,dite_eq_left m,dite_eq_left n] using congrFun e i
    exact congrArg Subtype.val (h eq)
  rintro ⟨v,i⟩ m
  by_cases b : v ∈ s
  · simp only [Function.uncurry,z,dite_eq_left b]
    exact g _ _ (mem_image_of_mem _ m)
  simp only [Function.uncurry,z,dite_eq_right b]

def localLabels (t : V → Mu) : LabelsAt (A (V × Mu)) V :=
  fun s n => Value.close fun a =>
    ∀ z : V → Mu → Mu, InjOn z s → a.Matches (Function.uncurry z) → n ∈ Labels.label t z s

theorem triple_label (t : V → Mu) (z : V → Mu → Mu)
    (hx : x ∈ s) (hy : y ∈ s) (hu : u ∈ s) :
    Labels.label (fun v : s => t v.val) (fun v => z v.val)
      {⟨x,hx⟩,⟨y,hy⟩,⟨u,hu⟩} = Labels.label t z {x,y,u} := by
  let a : s := ⟨x,hx⟩
  let b : s := ⟨y,hy⟩
  let c : s := ⟨u,hu⟩
  let f (v : s) := z v.val
  have eq : Labels.charged (fun v : s => t v.val) f {a,b,c} ↔ Labels.charged t z {x,y,u} := by
    have e (i : Mu) (u v w : s) : Free (Tags.G i) f u v w ↔
        Free (Tags.G i) z u.val v.val w.val := Iff.rfl
    simp [Labels.charged,e,a,b,c]
  have sp : {ν | Labels.splits f {a,b,c} ν} = {ν | Labels.splits z {x,y,u} ν} := by
    ext
    simp [Labels.splits,f,a,b,c]
  classical
  let choose (p : Prop) (S : Set Mu) := if h : p ∧ S.Nonempty then
    Labels.real (wellFounded_lt.min S h.2) else Labels.real Labels.zero
  exact congrArg₂ choose (propext eq) sp

theorem agrees (t : V → Mu) (inj : InjOn z {x,y,u}) (dist : Distinct x y u) :
    ∃ ν, ∀ w, InjOn w {x,y,u} → Agrees {x,y,u} ν z w →
      Labels.label t w {x,y,u} = Labels.label t z {x,y,u} := by
  let s := ({x,y,u} : Set V)
  let a : s := ⟨x,by simp [s]⟩
  let b : s := ⟨y,by simp [s]⟩
  let c : s := ⟨u,by simp [s]⟩
  have ds : Distinct a b c := ⟨fun e => dist.1 (congrArg Subtype.val e),
    fun e => dist.2.1 (congrArg Subtype.val e),fun e => dist.2.2 (congrArg Subtype.val e)⟩
  have lift (f : V → Mu → Mu) (m : InjOn f s) : Function.Injective (fun v : s => f v.val) :=
    fun a b h => Subtype.ext (m a.property b.property h)
  obtain ⟨ν,f⟩ := label_local (fun v : s => t v.val) (lift z inj) ds
  refine ⟨ν,fun w m e => ?_⟩
  have h := f _ (lift w m) (fun v _ i l => e _ v.property i l)
  exact (triple_label t w a.property b.property c.property).symm.trans
    (h.trans (triple_label t z a.property b.property c.property))



theorem value (t : V → Mu) (d : Distinct x y u)
    (m : a.Matches (Function.uncurry z)) (inj : InjOn z {x,y,u}) :
    ∃ b ≤ a, ∀ c ≤ b, ∀ n,
      (localLabels t {x,y,u} n).atCond c ↔ n ∈ Labels.label t z {x,y,u} := by
  have small : ({x,y,u} : Set V).Countable := by simp
  obtain ⟨ν,h⟩ := agrees t inj d
  obtain ⟨b,l,_,same⟩ := fixRows m small ν
  refine ⟨b,l,fun c k n => ⟨?_,?_⟩⟩
  · intro v
    obtain ⟨e,f,g⟩ := v c le_rfl
    obtain ⟨w,i,r⟩ := complete e small
    rw [← h w i (same _ (r.weaken (f.trans k)))]
    exact g w i r
  intro h₁ q d
  refine ⟨q,le_rfl,?_⟩
  intro w i r
  rw [h w i (same _ (r.weaken (d.trans k)))]
  exact h₁

theorem local_congr {t f : V → Mu} (e : EqOn t f s) (n : ℕ) :
    localLabels t s n = localLabels f s n := by
  unfold localLabels
  simp_rw [label_congr e]

end Continuum.Preparation.Batch.Arrays
end
