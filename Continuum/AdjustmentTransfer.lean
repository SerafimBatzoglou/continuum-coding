import Continuum.AdjustmentNames

/-! # Descent of short names through the partial-function step -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open BooleanTest Iteration.Final
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {m n : ℕ}

variable {i j : ℕ}

theorem reflect {R : Type} [Preorder R] (π : Projection R P) {r : R}
    {a b : Value P} (h : Same r (pull π a) (pull π b)) :
    Same (π.proj r) a b := by
  have aux (x y : Value P) (l : Same r (pull π x) (pull π y)) (p : P) (u : p ≤ π.proj r)
      (e : x.atCond p) : y.atCond p := by
    apply Value.regular
    intro q d
    obtain ⟨s,k,v⟩ := π.lift r q (d.trans u)
    exact ⟨_,v,(l s k).mp (x.down (v.trans d) e)⟩
  exact fun p u => ⟨aux _ _ h p u,aux _ _ (fun s k => (h s k).symm) p u⟩

theorem project_preserved {R : Type} [Preorder R] (π : Projection R P)
    (onto : Function.Surjective π.proj) (h : Preserved R κ) : Preserved P κ := by
  intro α l p g t s o
  obtain ⟨r,rfl⟩ := onto p
  apply h α l r (fun i j => pull π (g i j))
  · intro i
    rw [← pull_join]
    exact t i
  · exact fun q d => s _ (π.mono d)
  · intro j
    rw [← pull_join]
    exact o j

variable (s : StageData P i)

theorem Step.noNew (small : #I ≤ width i) (a : I → Value (Step s)) (p : Step s) :
    ∃ q ≤ p, ∃ b : I → Value P, ∀ j, Same q (a j) (pull (prior s) (b j)) := by
  let π := present s
  obtain ⟨r,rfl⟩ := present_onto s p
  obtain ⟨q,l,S,h⟩ := read_subset (height_reg i) (Adjust.closed (infinite i))
    (s.small.trans_lt (Order.lt_succ _)) (small.trans_lt (Order.lt_succ _))
    (OrderIso.refl _) (fun j => pull π (a j)) r
  let b (j : I) := Value.close (P := P) fun x => (j,x) ∈ S
  refine ⟨π.proj q,π.mono l,b,fun j => reflect π ?_⟩
  intro y k
  rw [← h j y k]
  constructor
  · intro t x u
    obtain ⟨z,d,g⟩ := t (x,y.2) ⟨u,le_rfl⟩
    exact ⟨z.1,d.1,g⟩
  · intro t x u
    obtain ⟨z,d,g⟩ := t x.1 u.1
    exact ⟨(z,x.2),⟨d,le_rfl⟩,g⟩

theorem Step.next_preserved : Preserved (Step s) (height (i+1)) :=
  project_preserved (present s) (present_onto s)
    (preserve (height_reg i) (Adjust.closed (infinite i))
      (s.small.trans_lt (Order.lt_succ _)) (OrderIso.refl _))



theorem Step.earlier_preserved (sz : κ ≤ width i) (old : Preserved P κ) :
    Preserved (Step s) κ := by
  intro α lt p g t single onto
  have bound : #(α.ToType × Index κ) ≤ width i :=
    Iteration.ListName.prod (infinite i)
      ((mk_toType _).le.trans ((lt_ord.mp lt).le.trans sz)) ((mk_ord_toType _).le.trans sz)
  obtain ⟨q,l,b,e⟩ := noNew s bound (fun j => g j.1 j.2) p
  apply old α lt q.prev (fun j k => b (j,k))
  · intro j
    apply (some_at ..).mpr
    intro r d
    obtain ⟨y,k,h⟩ := (prior s).lift q r d
    obtain ⟨z,u,a,m⟩ := (some_at ..).mp (t j) y (k.trans l)
    exact ⟨z.prev,((prior s).mono u).trans h,a,(e (j,a) z (u.trans k)).mp m⟩
  · intro r d j a c m v
    obtain ⟨y,k,h⟩ := (prior s).lift q r d
    exact single _ (k.trans l) j a c ((e (j,a) y k).mpr ((b (j,a)).down h m))
      ((e (j,c) y k).mpr ((b (j,c)).down h v))
  · intro a
    apply (some_at ..).mpr
    intro r d
    obtain ⟨y,k,h⟩ := (prior s).lift q r d
    obtain ⟨z,u,j,m⟩ := (some_at ..).mp (onto a) y (k.trans l)
    exact ⟨z.prev,((prior s).mono u).trans h,j,(e (j,a) z (u.trans k)).mp m⟩

theorem Step.keep (sz : κ ≤ width i) (old : Enumerates P κ μ) :
    Enumerates (Step s) κ μ := by
  obtain ⟨f,h⟩ := old
  refine ⟨fun j k => pull (prior s) (f j k),fun a p => ?_⟩
  obtain ⟨q,l,b,e⟩ := noNew s ((mk_ord_toType _).le.trans sz) a p
  obtain ⟨r,d,j,u⟩ := h b q.prev
  obtain ⟨t,v,g⟩ := (prior s).lift q r d
  exact ⟨t,v.trans l,j,fun k o m => (u k _ (((prior s).mono m).trans g)).trans
    (e k o (m.trans v)).symm⟩

def Hits.transfer (π : Projection X P) (h : Hits P κ I) : Hits X κ I where
  R j a := pull π (h.R j a)
  single j x y q := h.single j x y (π.proj q)
  onto a p := by
    obtain ⟨q,k,j,u⟩ := h.onto a (π.proj p)
    obtain ⟨r,d,l⟩ := π.lift p q k
    exact ⟨r,d,j,(h.R j a).down l u⟩

end Continuum.Preparation.Batch
end
