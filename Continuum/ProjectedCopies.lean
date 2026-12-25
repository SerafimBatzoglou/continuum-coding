import Continuum.ObservedRows

/-! # Read a proposed copy along one descending sequence above a common splitting condition -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

variable {D : Type} {π : Projection P (A (V × Mu))}

theorem decide_over [Countable D] [Nonempty D] (π : Projection P (A (V × Mu)))
    (f : D → I → Value P) (total : ∀ x, (⨆ i, f x i).atCond p) :
    ∃ a : A (V × Mu), ∃ g : D → I, ∀ x y z, ∃ q ≤ p, a ≤ π.proj q ∧
      (f x (g x)).atCond q ∧ (f y (g y)).atCond q ∧ (f z (g z)).atCond q := by
  obtain ⟨e,onto⟩ := exists_surjective_nat D
  let Cone := {q : P // q ≤ p}
  have step (n : ℕ) (q : Cone) :
      ∃ r : Cone, r.val ≤ q.val ∧ ∃ i, (f (e n) i).atCond r.val := by
    obtain ⟨r,rq,i,h⟩ := (some_at ..).mp (total (e n)) q q.property
    exact ⟨⟨r,rq.trans q.property⟩,rq,i,h⟩
  choose next le value hit using step
  let t := Nat.rec (motive := fun _ => Cone) (⟨p,le_rfl⟩ : Cone) next
  have down : Antitone (fun n => (t n).val) := antitone_nat_of_succ_le fun n => le n (t n)
  obtain ⟨a,lower⟩ := A.closed (fun n => π.proj (t n).val) (π.mono.comp_antitone down)
  choose k hk using onto
  let g := fun x => value (k x) (t (k x))
  have ok (x) (n) (lt : k x < n) : (f x (g x)).atCond (t n).val := by
    have u : (f (e (k x)) (g x)).atCond (t (k x+1)).val := hit _ _
    rw [hk] at u
    exact (f x (g x)).down (down lt) u
  refine ⟨a,g,fun x y z => ?_⟩
  let n := k x + k y + k z + 1
  exact ⟨_,(t n).property,lower n,ok x n (by unfold n; omega),ok y n (by unfold n; omega),
    ok z n (by unfold n; omega)⟩

open Language Source Presentation Presented

def possibleOver (π : Projection P (A (V × Mu))) (a : A (V × Mu))
    (low : Kappa → Kappa → Kappa → Value P) : Triples Kappa :=
  fun i j k => ∃ q, a ≤ π.proj q ∧ (low i j k).atCond q

theorem projectedCopy {δ : Mu} {e : Palette δ} {g : Kappa → V}
    {u : Seq} {r : Equiv.Perm ℕ} {low : Kappa → Kappa → Kappa → Value P}
    (size : #V ≤ ℵ_ 2)
    (h : NamedCopy u (PermutationAt.constant p r) low
      (fun i j => pull π (painted e (g i) j)) q) :
    ∃ (a : A (V × Mu)) (z : V → Mu → Mu), Function.Injective z ∧
      a.Matches (Function.uncurry z) ∧
      MonoCopy (pattern (word u r)) (possibleOver π a low)
        (fun i => e (fun j => z (g i) j.val)) := by
  obtain ⟨v,f,total,same,inj,edge⟩ := h
  have full : ∀ x, (⨆ i, f (serial (word u r) x) i).atCond q := by
    intro x
    apply total _ q le_rfl
    intro s hs
    obtain rfl := PermutationAt.constant_unique hs
    exact ⟨x,rfl⟩
  let _ : Nonempty (Source.V (word u r)) := ⟨Hub.c⟩
  obtain ⟨a,F,hits⟩ := decide_over π _ full
  obtain ⟨z,iz,m⟩ := completeRows size a
  refine ⟨a,z,iz,m,F,?_,?_,?_⟩
  · intro x y eq
    obtain ⟨s,l,_,hx,hy,_⟩ := hits x y y
    exact Source.injective _ ((inj _ _ _ _ s l hx hy).mpr eq)
  · intro x y
    obtain ⟨s,l,b,hx,hy,_⟩ := hits x y y
    exact (paint_read size (m.weaken b) (same _ _ s l hx)).trans
      (paint_read size (m.weaken b) (same _ _ s l hy)).symm
  · intro x y t E
    obtain ⟨s,l,b,hx,hy,ht⟩ := hits x y t
    refine ⟨s,b,edge _ _ _ _ _ _ s l ?_ hx hy ht⟩
    intro e he
    obtain rfl := PermutationAt.constant_unique he
    exact (edge_iff _ _ _ _).mp ⟨_,_,_,rfl,rfl,rfl,E⟩


theorem localLow {r : ℕ → Value P} {δ ν : Mu} {s : RealCode} (code : Codes s ν)
    (matchBits : ∀ q ≤ p, ∀ n, (r n).atCond q ↔ n ∈ s)
    (lo : (BooleanTest.low r δ).atCond p) : ν < δ := by
  by_contra! le
  apply lo p le_rfl
  intro q l
  obtain ⟨f,a,b,c,d⟩ := ground_codes code q
  refine ⟨q,le_rfl,ν,le,f,a,b,?_,?_⟩
  · intro i t k
    exact (matchBits _ (k.trans l) _).trans (c _ _ k)
  · intro i j t k
    exact (matchBits _ (k.trans l) _).trans (d _ _ _ k)

theorem projectedFree {t : V → Mu} {g : Kappa ↪ V} {i : Mu}
    {a : A (V × Mu)} {δ : Mu} {x : Kappa → Real P}
    (size : #V ≤ ℵ_ 2) (m : a.Matches (Function.uncurry z)) (inj : Function.Injective z)
    (tagged : ∀ v, t (g v) = i)
    (display : ∀ b c d, Distinct b c d → ∀ n, columns (x b) (x c) (x d) n =
      pull π (splitLabels t {g b,g c,g d} n))
    {b c d : Kappa} (dist : Distinct b c d) (same : Together (z ∘ g) δ b c d)
    (lo : possibleOver π a (edges x δ) b c d) : Free (Tags.G i) (z ∘ g) b c d := by
  by_contra bad
  have D : Distinct (g b) (g c) (g d) :=
    ⟨g.injective.ne dist.1,g.injective.ne dist.2.1,g.injective.ne dist.2.2⟩
  obtain ⟨ν,_,split,val⟩ := Labels.nonfree_label t z inj (tagged b) (tagged c) (tagged d) D bad
  obtain ⟨q,l,h⟩ := lo
  obtain ⟨s,k,hs⟩ := split_value t D size m inj
  obtain ⟨u,e,r⟩ := π.lift q s (k.trans l)
  apply split
  apply same
  apply localLow (Labels.real_codes ν) _ (Value.down _ e h)
  intro v j n
  rw [display b c d dist n,← val]
  exact hs _ ((π.mono j).trans r) _


end Continuum.Iteration.Prescribe
end
