module

public import Continuum.SplitValues

/-! # A splitting law independent of the graph choices

Any prescribed countable word can be written at one fresh coordinate
of countably many disjoint rows with identical earlier columns. The
word can itself be named. Thus even the representatives used to
instantiate the missing-tag argument can be chosen after splitting.
-/

@[expose] public section
noncomputable section
namespace Continuum.A.ArrayName
open Set Cardinal Value Tags Presentation
open BooleanTest.Truth (join)

variable {B : Set Mu} {P : Type} [Preorder P] (z : ArrayName B P)

structure Rich : Prop where
  total : ∀ v δ, (⨆ y, z v δ y) = ⊤
  function : ∀ v δ y w p, (z v δ y).atCond p → (z v δ w).atCond p → y = w
  separate : ∀ v w, v ≠ w → ∀ p : P, ∃ q ≤ p, ∃ δ y d, y ≠ d ∧
    (z v δ y).atCond q ∧ (z w δ d).atCond q
  rows : ∀ (L : Set ℕ) (f : Kappa → L → VertexSet B → Value P) (p : P),
    (∀ i l, (⨆ v, f i l v).atCond p) →
    (∀ q ≤ p, ∀ i k l m v w, (f i l v).atCond q → (f k m w).atCond q →
      (i = k ∧ l = m ↔ v = w)) →
    (∀ q ≤ p, ∀ i k l v w, (f i l v).atCond q → (f k l w).atCond q → v.1 = w.1) →
    ∀ w : ℕ → Mu → Value P, (∀ a, (⨆ y, w a y).atCond p) →
    ∃ r ≤ p, ∃ (Y : ℕ ↪ Kappa) (v : ℕ → L → VertexSet B) (ν : Mu) (d : ℕ → Mu),
      (∀ a l, (f (Y a) l (v a l)).atCond r) ∧
      (∀ a, (w a (d a)).atCond r) ∧
      (∀ a b l δ, δ < ν → ∃ y, (z (v a l) δ y).atCond r ∧ (z (v b l) δ y).atCond r) ∧
      ∀ a l, (z (v a l) ν (d a)).atCond r

theorem rich (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    Rich (B := B) entry := by
  refine ⟨entry_total,fun _ _ _ _ _ => entry_unique,fun _ _ h => entry_inj h,?_⟩
  intro L f p total inj tags w word
  let F : Petals Kappa L p := ⟨f,total,fun q l i k a b v h g =>
    (inj q l i k a b v v h g).mpr rfl,tags⟩
  have big : ℵ₁ < #Kappa := by
    rw [show #Kappa = ℵ_ 2 from mk_ord_toType _,← succ_mu]
    exact Order.lt_succ _
  obtain ⟨q,le,d,seen⟩ := decide_list p (fun a y r => (w a y).atCond r)
    (fun _ _ _ _ h => Value.down _ h) (fun r h a => (some_at ..).mp (word a) r h)
  obtain ⟨r,l,Y,v,ν,_,val,dom,eq,fix⟩ := (F.lists big le).assign_dense ch d le_rfl
  refine ⟨r,l.trans le,Y,v,ν,d,val,fun a => Value.down _ l (seen a),?_,?_⟩
  · intro a b u δ lt
    refine ⟨_,entry_of (dom a u δ lt.le),?_⟩
    rw [eq a b u δ lt]
    exact entry_of (dom b u δ lt.le)
  · intro a u
    rw [← fix a u]
    exact entry_of (dom a u ν le_rfl)

theorem Rich.law {x : ArrayName B Unit} (h : Rich x) : Law x := by
  refine ⟨h.total,h.function,h.separate,?_⟩
  intro j miss L f p total inj tags
  cases p
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Slot j × ℕ)
  let d := Function.extend e (fun a => label j a.1) (fun _ => Labels.zero)
  let w (n : ℕ) (y : Mu) := Value.const Unit (d n = y)
  obtain ⟨_,_,Y,v,ν,t,seen,word,same,fix⟩ :=
    h.rows L f () total inj tags w (fun n => (join _).mpr ⟨_,rfl⟩)
  let E : (Slot j × ℕ) ↪ Kappa := (⟨e,he⟩ : (Slot j × ℕ) ↪ ℕ).trans Y
  have read (a : Slot j × ℕ) (l) : (x (v (e a) l) ν (label j a.1)).atCond () := by
    have eq : label j a.1 = t (e a) :=
      (he.extend_apply (fun a => label j a.1) (fun _ => Labels.zero) a).symm.trans (word _)
    rw [eq]
    exact fix _ _
  simp only [groups,join,all_at,pick,inf_at]
  refine ⟨E,fun b b₁ u edge i k m l => ⟨_,_,_,seen (e (b,i)) l,seen (e (b₁,k)) l,
    seen (e (u,m)) l,?_⟩⟩
  simp only [free,join,all_at,inf_at]
  refine ⟨ν,?_,⟨(_,_,_),j,fun h => miss (h.symm ▸ (v (e (b,i)) l).1.property),
    b,b₁,u,rfl,rfl,rfl,edge⟩,read (b,i) l,read (b₁,k) l,read (u,m) l⟩
  intro δ
  obtain ⟨y,a,g⟩ := same (e (b,i)) (e (b₁,k)) l _ δ.property
  obtain ⟨z,a',g'⟩ := same (e (b,i)) (e (u,m)) l _ δ.property
  exact ⟨y,a,g,(h.function _ _ _ _ () a a').symm ▸ g'⟩

end Continuum.A.ArrayName
end
