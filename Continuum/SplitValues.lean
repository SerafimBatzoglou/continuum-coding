module

public import Continuum.AfterDescent
public import Continuum.GroundTest

/-! # The splitting functions as a single system of Boolean graphs

The same statement about the graphs can be evaluated in the Boolean
algebra of A or in the truth values of the intermediate universe.
Reindexing reduces its group clause to all injections out of κ × L.
-/

@[expose] public section
noncomputable section
namespace Continuum.A
open Set Cardinal Value Tags Presentation

variable {P : Type} [Preorder P] {B : Set Mu}

abbrev ArrayName (B : Set Mu) (P : Type) [Preorder P] :=
  VertexSet B → Mu → Mu → Value P

namespace ArrayName

variable (z : ArrayName B P)

def free (a b c : VertexSet B) : Value P :=
  ⨆ ν : Mu, (⨅ δ : Iio ν, ⨆ y : Mu, z a δ y ⊓ (z b δ y ⊓ z c δ y)) ⊓
    (⨆ x : {t : Mu × Mu × Mu // G a.1.val t.1 t.2.1 t.2.2},
      z a ν x.val.1 ⊓ (z b ν x.val.2.1 ⊓ z c ν x.val.2.2))

def pick {L : Set ℕ} (f : Kappa → L → VertexSet B → Value P) (i k m : Kappa)
    (l : L) : Value P :=
  ⨆ a, ⨆ b, ⨆ c, f i l a ⊓ (f k l b ⊓ (f m l c ⊓ free z a b c))

def groups {L : Set ℕ} (f : Kappa → L → VertexSet B → Value P) (j : Mu) : Value P :=
  ⨆ Y : (Slot j × ℕ) ↪ Kappa, ⨅ b, ⨅ u, ⨅ w, ⨅ _ : K (rep j) b u w,
    ⨅ n, ⨅ m, ⨅ k, ⨅ l, pick z f (Y (b,n)) (Y (u,m)) (Y (w,k)) l

structure Law : Prop where
  total : ∀ v δ, (⨆ y, z v δ y) = ⊤
  function : ∀ v δ y w p, (z v δ y).atCond p → (z v δ w).atCond p → y = w
  separate : ∀ v w, v ≠ w → ∀ p : P, ∃ q ≤ p, ∃ δ y d, y ≠ d ∧
    (z v δ y).atCond q ∧ (z w δ d).atCond q
  rows : ∀ j ∉ B, ∀ (L : Set ℕ) (f : Kappa → L → VertexSet B → Value P) (p : P),
    (∀ i l, (⨆ v, f i l v).atCond p) →
    (∀ q ≤ p, ∀ i k l m v w, (f i l v).atCond q → (f k m w).atCond q →
      (i = k ∧ l = m ↔ v = w)) →
    (∀ q ≤ p, ∀ i k l v w, (f i l v).atCond q → (f k l w).atCond q → v.1 = w.1) →
      (groups z f j).atCond p

theorem forcing (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    Law (B := B) entry := by
  refine ⟨entry_total,fun _ _ _ _ _ => entry_unique,fun _ _ h => entry_inj h,?_⟩
  intro j miss L f p total inj tags
  let F : Petals Kappa L p := ⟨f,total,fun q l i k a b v h g =>
    (inj q l i k a b v v h g).mpr rfl,tags⟩
  have big : ℵ₁ < #Kappa := by
    rw [show #Kappa = ℵ_ 2 from mk_ord_toType _,← succ_mu]
    exact Order.lt_succ _
  exact F.groups ch big miss

open BooleanTest.Truth (join)

def eval (x : ArrayName B Unit) (h : Law x) (v : VertexSet B) (δ : Mu) : Mu :=
  Classical.choose ((join _).mp (show (⨆ y, x v δ y).atCond () by rw [h.total]; trivial))

variable {x : ArrayName B Unit} (h : Law x)

theorem eval_iff (v δ y) : (x v δ y).atCond () ↔ eval x h v δ = y := by
  have a : (x v δ (eval x h v δ)).atCond () := Classical.choose_spec
    ((join _).mp (show (⨆ y, x v δ y).atCond () by rw [h.total]; trivial))
  exact ⟨h.function v δ _ _ () a,fun e => e ▸ a⟩

theorem injective : Function.Injective (eval x h) := by
  intro a b e
  by_contra bad
  obtain ⟨_,_,δ,y,d,n,u,v⟩ := h.separate a b bad ()
  exact n (((eval_iff h ..).mp u).symm.trans ((congrFun e δ).trans ((eval_iff h ..).mp v)))

theorem free_iff (a b c : VertexSet B) :
    (free x a b c).atCond () ↔ Free (G a.1.val) (eval x h) a b c := by
  simp only [free,join,inf_at,all_at,eval_iff h]
  constructor
  · rintro ⟨ν,g,⟨⟨u,v,w⟩,edge⟩,r,s,t⟩
    refine ⟨ν,fun δ lt => ?_,by rw [r,s,t]; exact edge⟩
    obtain ⟨_,m,n,k⟩ := g ⟨δ,lt⟩
    exact ⟨m.trans n.symm,m.trans k.symm⟩
  · rintro ⟨ν,g,edge⟩
    exact ⟨ν,fun δ => ⟨_,rfl,(g _ δ.property).1.symm,(g _ δ.property).2.symm⟩,
      ⟨(_,_,_),edge⟩,rfl,rfl,rfl⟩

theorem decoded (j : Mu) (miss : j ∉ B) (L : Set ℕ) (v : Kappa × ↥L ↪ VertexSet B)
    (tags : ∀ i k l, (v (i,l)).1 = (v (k,l)).1) :
    ∃ Y : (Slot j × ℕ) ↪ Kappa, ∀ b u w, K (rep j) b u w →
      ∀ a d k l, Free (G (v (Y (b,a),l)).1.val) (eval x h)
        (v (Y (b,a),l)) (v (Y (u,d),l)) (v (Y (w,k),l)) := by
  let f i l b := Value.const Unit (v (i,l) = b)
  have r := h.rows j miss L f () (fun i l => (join _).mpr ⟨_,rfl⟩)
    (by
      intro q _ i k l m a b y z
      change v (i,l) = a at y
      change v (k,m) = b at z
      rw [← y,← z,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq])
    (by
      intro q _ i k l a b y z
      change v (i,l) = a at y
      change v (k,l) = b at z
      rw [← y,← z]
      exact tags _ _ _)
  simp only [groups,join,all_at,pick,inf_at,f,Value.const,free_iff h] at r
  obtain ⟨Y,a⟩ := r
  refine ⟨Y,fun b u w edge n m k l => ?_⟩
  obtain ⟨_,_,_,rfl,rfl,rfl,good⟩ := a b u w edge n m k l
  exact good

end ArrayName
end Continuum.A
end
