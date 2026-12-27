import SingularForest
/-! Dense decisions of an antichain in a protected cone can be taken with
    one common lower bound on all upper tails. -/
namespace SingularProduct
open Continuum Cardinal Set
variable {θ ρ : Cardinal.{0}} {F : ℕ → Type} [∀ n, Preorder (F n)] {n : ℕ}
    {C R : Type} [Preorder C] [Preorder R]

theorem cohenKnaster {X : Type} (reg : θ.IsRegular) (few : Delta.FewRoots θ X) :
    PairKnaster (Order.succ θ) (Cohen X Bool) := by
  intro I q big
  obtain ⟨r,s,sys,hs⟩ := Delta.large_system reg few
    (fun i => (q i).supp) (Order.succ_le_iff.mp big)
      fun i => (lt_aleph0_iff_set_finite.mpr (q i).fin).trans_le reg.aleph0_le
  obtain ⟨i⟩ := mk_ne_zero_iff.mp ((aleph0_pos.trans_le reg.aleph0_le).trans hs).ne'
  let _ := ((q i.val).fin.subset (sys.1 _ i.property)).to_subtype
  obtain ⟨t,sub,ht,eq⟩ := Delta.thin reg.aleph0_le s hs
    (fun j => fun v : r => (q j).val v.val) (mk_le_aleph0.trans reg.aleph0_le)
  refine ⟨t,Order.succ_le_iff.mpr ht,?_⟩
  intro j hj k hk
  by_cases e : j = k
  · subst k
    exact ⟨_,le_rfl,le_rfl⟩
  apply Cohen.compat
  intro v hv
  have hr := sys.2 j (sub hj) k (sub hk) e hv
  exact congrFun (eq j hj k hk) ⟨v,hr⟩

abbrev Early (F : ℕ → Type) (n : ℕ) := ∀ j : Fin n, F j.val
def early (p : Full F) (n : ℕ) : Early F n := fun j => p j.val

/-- The criterion applies to a restricted product as well as to an
    unrestricted one. It is local to the one row being protected. -/
def LocalPair (ρ : Cardinal.{0}) {P : Type} [Preorder P] (G : P → R → Prop) :=
  ∀ {I : Type}, ρ ≤ #I → ∀ (a : I → P) (b : I → R), (∀ i, G (a i) (b i)) →
    ∃ i j, i ≠ j ∧ Compatible (a i) (a j) ∧ Compatible (b i) (b j)

theorem protect (inf : ℵ₀ ≤ θ) (eq : Order.succ θ = ρ)
    (size : ∀ j < n, #(F j) ≤ θ) (cl : ∀ j > n, Through ρ (F j))
    (kn : PairKnaster ρ C) {p : Full F × C} (B : AntichainDecisions ρ p R)
    {G : F n → R → Prop} (cc : LocalPair ρ G)
    (good : ∀ i q, q ≤ p → ∃ r ≤ q, ∃ y, B.D i y r ∧ G (r.1 n) y) : False := by
  let E (i : Index ρ) (t : Tail F n) := ∃ r ≤ p, t ≤ back r.1 n ∧
    ∃ y, B.D i y r ∧ G (r.1 n) y
  have dense (i : Index ρ) (t : Tail F n) (l : t ≤ back p.1 n) :
      ∃ u ≤ t, E i u := by
    let q : Full F × C := (replaceTail p.1 n t,p.2)
    have qp : q ≤ p := by
      refine ⟨?_,le_rfl⟩
      intro j
      by_cases h : n < j
      · simpa only [q,replaceTail,back,dite_eq_left h] using l ⟨j,h⟩
      · simp [q,replaceTail,h]
    obtain ⟨r,k,y,d,g⟩ := good i q qp
    have br : back r.1 n ≤ t := by
      intro j
      simpa only [q,replaceTail,back,dite_eq_left j.property] using k.1 j.val
    exact ⟨_,br,r,k.trans qp,le_rfl,y,d,g⟩
  have down (i : Index ρ) (s t : Tail F n) (l : t ≤ s) : E i s → E i t := by
    rintro ⟨r,k,a,b⟩
    exact ⟨r,k,l.trans a,b⟩
  have hρ : ℵ₀ ≤ ρ := inf.trans ((Order.le_succ _).trans_eq eq)
  obtain ⟨t,_,d⟩ := meet (tailClosed cl) hρ (mk_ord_toType _).le (back p.1 n) E dense down
  choose r _ back_le y hy hg using d
  obtain ⟨s,large,hc⟩ := kn (fun i => (r i).2) (mk_ord_toType _).ge
  have small : #(Early F n) ≤ θ := by
    rw [mk_pi]
    apply (prod_le_prod (fun i : Fin n => #(F i.val)) (fun _ => θ)
      fun i => size i.val i.isLt).trans
    rw [prod_const',mk_fintype]
    exact power_nat_le inf
  obtain ⟨u,sub,sz,same⟩ := Delta.thin inf s (Order.succ_le_iff.mp (eq.le.trans large))
    (fun i => early (r i).1 n) small
  obtain ⟨i,j,ne,⟨x,l,k⟩,c⟩ := cc (eq.ge.trans (Order.succ_le_iff.mpr sz))
    (fun i : u => (r i.val).1 n) (fun i => y i.val) (fun i => hg i.val)
  obtain ⟨v,a,b⟩ := hc _ (sub i.property) _ (sub j.property)
  have pair (m : ℕ) : Compatible ((r i.val).1 m) ((r j.val).1 m) := by
    rcases lt_trichotomy m n with lt|rfl|gt
    · have e : (r i.val).1 m = (r j.val).1 m :=
        congrFun (same _ i.property _ j.property) ⟨m,lt⟩
      exact ⟨_,le_rfl,e.le⟩
    · exact ⟨x,l,k⟩
    · exact ⟨t ⟨m,gt⟩,back_le _ ⟨m,gt⟩,back_le _ ⟨m,gt⟩⟩
  choose z zi zj using pair
  exact B.conflict (fun e => ne (Subtype.ext e)) (hy i.val) (hy j.val)
    ⟨(z,v),⟨zi,a⟩,⟨zj,b⟩⟩ c

end SingularProduct
