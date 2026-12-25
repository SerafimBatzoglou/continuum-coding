module

public import Continuum.PresentationNames

/-! # A copy in the universal pattern with locally determined images -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest.Presented
open Language Source Presentation

variable {P : Type} [Preorder P] {p q : P}
variable (u : Seq) (e : Equiv.Perm ℕ)

theorem same_len (n : ℕ) :
    (spine (word u e)).len n = (forest u).len (node u e n) := by
  simp [Forest.len,spine,forest,node,truncate]

def ring (x : (spine (word u e)).Point) : (forest u).Point :=
  ⟨node u e x.1, Fin.cast (same_len u e _) x.2⟩

def embed := Hub.map (ring u e)

def index : Vertex u → ℕ
  | .c => 0
  | .d => 1
  | .node x => label x.1.level x.2.val

theorem recover (x : V (word u e)) :
    index u (embed u e x) = serial (word u e) x := by cases x <;> rfl

theorem injective : Function.Injective (embed u e) := by
  intro x y h
  apply Source.injective (word u e)
  rw [← recover,← recover,h]

private theorem shift {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (i : Fin n) :
    Fin.cast h (i + 1) = Fin.cast h i + 1 := by subst m; rfl

theorem adjacent {x y : (spine (word u e)).Point} (a : (spine (word u e)).Adj x y) :
    (forest u).Adj (ring u e x) (ring u e y) := by
  have step (x) : ring u e ((spine (word u e)).step x) = (forest u).step (ring u e x) := by
    exact congrArg (Sigma.mk _) (shift (same_len u e x.1) x.2)
  have vertical (n m) (h : (spine (word u e)).child n m) :
      (forest u).Adj (ring u e ((spine (word u e)).root n))
        (ring u e ((spine (word u e)).root m)) := by
    change m = n+1 at h
    subst m
    refine Or.inr (Or.inr ⟨?_,?_,Or.inl ⟨rfl,?_⟩⟩)
    · exact congrArg (Sigma.mk _) (Fin.ext rfl)
    · exact congrArg (Sigma.mk _) (Fin.ext rfl)
    · intro i hi
      change i ≤ n at hi
      simp [ring,Forest.root,node,truncate,hi,Nat.le_succ_of_le hi]
  rcases a with rfl|rfl|⟨hx,hy,h⟩
  · exact Or.inl (step _).symm
  · exact Or.inr (Or.inl (step _).symm)
  · rw [hx,hy]
    exact h.elim (vertical _ _) (fun v => (forest u).symm (vertical _ _ v))

theorem maps {x y z : V (word u e)} (h : pattern (word u e) x y z) :
    K u (embed u e x) (embed u e y) (embed u e z) := by
  have inj := injective u e
  obtain ⟨⟨a,b,c⟩,d⟩ := h
  refine ⟨⟨inj.ne a,inj.ne b,inj.ne c⟩,?_⟩
  rcases d with rfl|rfl|rfl|d
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · right; right; right
    cases x <;> cases y <;> cases z <;> simp [Hub.link,embed,Hub.map] at d ⊢ <;>
      exact adjacent u e d

def depth : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => (Cantor.unpair n).1

theorem depth_label (n i : ℕ) : depth (label n i) = n := by
  simp [label,depth]

private theorem fin_heq {n m : ℕ} {i : Fin n} {j : Fin m} (e : n = m)
    (v : i.val = j.val) : HEq i j := by
  subst m
  exact heq_of_eq (Fin.ext v)

theorem compare {e f : Equiv.Perm ℕ} {x : V (word u e)} {y : V (word u f)}
    (eq : serial _ x = serial _ y)
    (same : node u e (depth (serial _ x)) = node u f (depth (serial _ x))) :
    embed u e x = embed u f y := by
  cases x <;> cases y <;> simp [serial,label] at eq ⊢ <;> try rfl
  rename_i x y
  rcases x with ⟨n,i⟩
  rcases y with ⟨m,k⟩
  obtain ⟨rfl,h⟩ := Cantor.inj eq
  simp only [serial,depth_label] at same
  apply congrArg Hub.node
  change (⟨node u e n,_⟩ : (forest u).Point) = ⟨node u f n,_⟩
  exact Sigma.ext same (by
    exact fin_heq (congrArg (forest u).len same) h)

end Continuum.BooleanTest.Presented
end
