import Continuum.ArbitraryBranches
import Continuum.LevelBijections

/-! # Relabel a tree without changing its forcing order (unified §§1,5) -/

noncomputable section
namespace Continuum.GroundBranch.System
open Cardinal Set

variable {ρ : Cardinal.{0}} {X : Index ρ → Type}
    (T : System X) (e : (Σ i, X i) ↪ Index ρ)

def Extends (v u : Σ i, X i) : Prop :=
  ∃ l : u.1 < v.1, T.down l v.2 = u.2

def Normal (T : System X) := ∀ i j (l : i < j), Function.Surjective (T.down l)

theorem preceding {u v w : Σ i, X i} (a : T.Extends w v) (b : T.Extends v u) :
    T.Extends w u := by
  obtain ⟨k,c⟩ := a
  obtain ⟨l,d⟩ := b
  exact ⟨l.trans k,by rw [← T.commute l k,c,d]⟩

theorem compare {u v w : Σ i, X i} (a : T.Extends w u) (b : T.Extends w v) :
    T.Extends v u ∨ u = v ∨ T.Extends u v := by
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  change ∃ k : i < w.1, T.down k w.2 = x at a
  change ∃ k : j < w.1, T.down k w.2 = y at b
  obtain ⟨k,rfl⟩ := a
  obtain ⟨l,rfl⟩ := b
  rcases lt_trichotomy i j with m|m|m
  · exact .inl ⟨m,T.commute m l _⟩
  · subst j
    exact .inr (.inl rfl)
  · exact .inr (.inr ⟨m,T.commute m k _⟩)

variable (ne : ∀ i, Nonempty (X i))

def labeled (T : System X) (e : (Σ i, X i) ↪ Index ρ) (ne : ∀ i, Nonempty (X i)) :
    LevelTree ρ where
  level i := range fun x => e ⟨i,x⟩
  pred x y := ∃ u v, e u = x ∧ e v = y ∧ T.Extends v u
  onto i := ⟨_,Classical.choice (ne i),rfl⟩
  disjoint := by
    rintro i j _ ⟨x,rfl⟩ ⟨y,b⟩
    exact congrArg Sigma.fst (e.injective b.symm)
  typed := by
    rintro _ _ ⟨u,v,rfl,rfl,l,_⟩
    exact ⟨u.1,v.1,⟨u.2,rfl⟩,⟨v.2,rfl⟩,l⟩
  trans := by
    rintro _ _ _ ⟨u,v,rfl,rfl,a⟩ ⟨t,w,b,rfl,c⟩
    obtain rfl := e.injective b
    exact ⟨u,w,rfl,rfl,T.preceding c a⟩
  previous := by
    rintro i j _ l ⟨x,rfl⟩
    refine ⟨e ⟨i,T.down l x⟩,⟨⟨_,rfl⟩,⟨_,_,rfl,rfl,l,rfl⟩⟩,?_⟩
    rintro _ ⟨⟨y,rfl⟩,u,v,a,b,h⟩
    obtain rfl := e.injective a
    obtain rfl := e.injective b
    obtain ⟨_,k⟩ := h
    exact congrArg (fun z => e ⟨i,z⟩) k.symm
  linear := by
    rintro _ _ _ ⟨u,w,rfl,rfl,a⟩ ⟨v,w',rfl,h,b⟩
    obtain rfl := e.injective h
    rcases T.compare a b with f|f|f
    · exact .inl ⟨u,v,rfl,rfl,f⟩
    · exact .inr (.inl (congrArg e f))
    · exact .inr (.inr ⟨v,u,rfl,rfl,f⟩)

def node (u : Σ i, X i) : (T.labeled e ne).Node := ⟨e u,u.1,u.2,rfl⟩

theorem node_bijective : Function.Bijective (T.node e ne) := by
  refine ⟨fun _ _ h => e.injective (congrArg LevelTree.Node.val h),?_⟩
  rintro ⟨_,i,x,rfl⟩
  exact ⟨⟨i,x⟩,rfl⟩

theorem node_le (v u : Σ i, X i) :
    T.node e ne v ≤ T.node e ne u ↔ v = u ∨ T.Extends v u := by
  constructor
  · rintro (h|⟨x,y,a,b,d⟩)
    · exact .inl ((T.node_bijective e ne).1 h)
    · change e x = e u at a
      change e y = e v at b
      rw [e.injective a,e.injective b] at d
      exact .inr d
  · rintro (rfl|d)
    · exact le_rfl
    · exact .inr ⟨u,v,rfl,rfl,d⟩

end Continuum.GroundBranch.System
end
