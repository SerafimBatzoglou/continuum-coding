import Continuum.ForestProducts

/-! # Reading a whole array on ordered fronts and lifting any short subarray -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {R : Type} [Preorder R] {τ : Cardinal.{0}} {G : Ranked R P ρ}
    {a c d : R} {u : Set I}

variable {K : Type}

theorem array_readings (s : G.Fuses τ) (sz : #J ≤ ρ)
    (X : J → K → Value R) (tot : ∀ j, (⨆ k, X j k).atCond a) :
    ∃ Y : J → K → Value P, (∀ j, (⨆ k, Y j k).atCond (G.proj a)) ∧
      ∀ {T : Type}, #T < ρ → ∀ (v : T → J) p, p ≤ G.proj a →
        ∃ c ≤ a, G.proj c ≤ p ∧ ∀ i k d, d ≤ c →
          (Y (v i) k).atCond (G.proj d) → (X (v i) k).atCond d := by
  obtain ⟨e⟩ := (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  let A (j : J) (x : R) := ∃ k, (X j k).atCond x
  let W := Function.extend e A (fun _ _ => True)
  have eq (j) : W (e j) = A j := e.injective.extend_apply _ _ _
  obtain ⟨H,ok,m⟩ := Ranked.history s a W (by
    intro i x l
    by_cases b : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := b
      rw [eq]
      exact (some_at ..).mp (tot j) x l
    unfold W
    rw [Function.extend_apply' _ _ _ b]
    exact ⟨x,le_rfl,trivial⟩)
  let Y (j : J) (k : K) := Value.close (fun q =>
    ∃ x ∈ (H (e j)).labels, q ≤ G.proj x ∧ (X j k).atCond x)
  refine ⟨Y,?_,?_⟩
  · intro j
    apply (some_at ..).mpr
    intro q l
    obtain ⟨x,n,r,d,y⟩ := (H (e j)).pred q l
    have h : A j x := eq j ▸ m (e j) x n
    obtain ⟨k,t⟩ := h
    exact ⟨r,d,k,fun _ w => ⟨_,le_rfl,x,n,w.trans y,t⟩⟩
  intro T small v p l
  obtain ⟨t,g⟩ := s.reg.strict_bound small (fun i => e (v i))
  obtain ⟨x,n,q,y,z⟩ := (H t).pred p l
  obtain ⟨c,k,b⟩ := G.lift _ _ z
  refine ⟨c,k.trans ((H t).below x n).1,b.trans y,?_⟩
  intro i j d h w
  apply Value.regular
  intro r u
  obtain ⟨p',o,f,m,t',e'⟩ := w (G.proj r) (G.mono u)
  obtain ⟨d',d'r,v'⟩ := G.lift _ _ o
  have dx := d'r.trans (u.trans (h.trans k))
  have df := (ok _ t (g i) x n f m ⟨_,G.mono dx,v'.trans t'⟩).2 d' dx (v'.trans t')
  exact ⟨d',d'r,Value.down _ df e'⟩



theorem ProductCC.lift {L : I → Levels P θ ρ} (cc : ProductCC L)
    (gap : θ < ρ) (s : G.Fuses τ) : ProductCC (fun i => moveTree G.toProjection (L i)) := by
  intro u sz X a tot
  have small := sz.trans gap
  have size : #(Index ρ × u) ≤ ρ :=
    Iteration.ListName.prod s.reg.unct.le (mk_ord_toType _).le small.le
  obtain ⟨Y,g,read⟩ := array_readings s size (a := a)
    (fun t => X t.1 t.2) (fun t => tot t.1 t.2)
  obtain ⟨p,l,j,k,lt,w⟩ := cc u sz (fun j b => Y (j,b)) (G.proj a) (fun j b => g (j,b))
  have sm : #(u ⊕ u) < ρ := by
    rw [mk_sum,lift_id]
    exact add_lt_of_lt s.reg.unct.le small small
  obtain ⟨c,d,e,f⟩ := read sm (Sum.elim (fun b => (j,b)) (fun b => (k,b))) p l
  refine ⟨c,d,j,k,lt,?_⟩
  intro b r h
  obtain ⟨q,y,v,z,m,n,o⟩ := w b _ ((G.mono h).trans e)
  obtain ⟨x,t,u⟩ := G.lift _ _ y
  exact ⟨x,t,v,z,f (.inl b) v x (t.trans h) (Value.down _ u m),
    f (.inr b) z x (t.trans h) (Value.down _ u n),agree_iff.mpr (o.down u)⟩

end Continuum.Preparation.Batch.Grove
end
