import SingularPreservation
namespace SingularProduct
open Continuum Cardinal Set
variable {θ ρ : Cardinal.{0}} {F : ℕ → Type} [∀ n, Preorder (F n)]
  {C : Type} [Preorder C] {n : ℕ}

abbrev Final (F : ℕ → Type) (n : ℕ) := ∀ j : {j // n ≤ j}, F j.val
def rest (p : Full F) (n : ℕ) : Final F n := fun j => p j.val
def insertRest (p : Full F) (n : ℕ) (t : Final F n) : Full F :=
  fun j => if h : n ≤ j then t ⟨j,h⟩ else p j

theorem separate (inf : ℵ₀ ≤ θ) (eq : Order.succ θ = ρ) (reg : RegularHeight ρ)
    (cc : ChainCondition ρ (C × Early F n))
    (cl : ∀ j ≥ n, ShortClosed ρ (F j)) :
    RegularIn ρ (Full F × C) := by
  intro α lt p f _ single co
  have closed : ShortClosed ρ (Final F n) := by
    intro i x h
    choose v l using fun j : {j // n ≤ j} =>
      cl j.val j.property i (fun a => x a j) (fun _ _ k => h k j)
    exact ⟨v,fun a j => l j a⟩
  let E (z : Index ρ) (t : Final F n) :=
    ∃ q ≤ p, rest q.1 n = t ∧ ∃ i a, z ≤ a ∧ (f i a).atCond q
  have dense (z : Index ρ) (t : Final F n) (k : t ≤ rest p.1 n) :
      ∃ s ≤ t, E z s := by
    let q : Full F × C := (insertRest p.1 n t,p.2)
    have l : q ≤ p := by
      refine ⟨?_,le_rfl⟩
      intro j
      by_cases h : n ≤ j
      · simpa only [q,insertRest,rest,dite_eq_left h] using k ⟨j,h⟩
      · simp [q,insertRest,h]
    obtain ⟨r,u,i,w⟩ := (Value.some_at ..).mp (co z) q l
    obtain ⟨s,v,a,d⟩ := (Value.some_at ..).mp w r le_rfl
    refine ⟨rest s.1 n,?_,s,v.trans (u.trans l),rfl,i,a.val,a.property,d⟩
    intro j
    simpa only [q,rest,insertRest,dite_eq_left j.property] using (v.trans u).1 j.val
  obtain ⟨t,dec,h⟩ := closed.sequence (rest p.1 n) E dense
  choose q qp back i a ge d using fun z => (h z).2
  have big : ρ ≤ #(range a) := by
    by_contra! small
    obtain ⟨z,l⟩ := strictBound reg small (fun x : range a => x.val)
    exact (ge z).not_gt (l ⟨_,mem_range_self z⟩)
  choose rep repEq using fun x : range a => x.property
  have sz : #α.ToType ≤ θ :=
    (mk_toType α).le.trans (Order.lt_succ_iff.mp ((lt_ord.mp lt).trans_eq eq.symm))
  have large : θ < #(univ : Set (range a)) := by
    rw [mk_univ]
    exact Order.succ_le_iff.mp (eq.le.trans big)
  obtain ⟨u,_,large,same⟩ := Delta.thin inf univ large (fun x => i (rep x)) sz
  let z (x : u) := rep x.val
  obtain ⟨x,y,ne,⟨b,w⟩,b1,b2⟩ := cc.many
    (fun x : u => ((q (z x)).2,early (q (z x)).1 n))
    (eq.ge.trans (Order.succ_le_iff.mpr large))
  obtain ⟨m,mx,my⟩ := dec.directed_ge (z x) (z y)
  let r : Full F × C := (fun j => if l : n ≤ j then t m ⟨j,l⟩
    else w ⟨j,not_le.mp l⟩,b)
  have low (v : u) (g : t m ≤ t (z v))
      (k : (b,w) ≤ ((q (z v)).2,early (q (z v)).1 n)) : r ≤ q (z v) := by
    refine ⟨?_,k.1⟩
    intro j
    by_cases l : n ≤ j
    · rw [← back (z v)] at g
      simpa only [r,dite_eq_left l,rest] using g ⟨j,l⟩
    · simpa only [r,dite_eq_right l,early] using k.2 ⟨j,not_le.mp l⟩
  have rx := low x mx b1
  have ry := low y my b2
  have dy := (f _ _).down ry (d (z y))
  have ii : i (z x) = i (z y) := same _ x.property _ y.property
  rw [← ii] at dy
  have e := single r (rx.trans (qp _)) _ _ _ ((f _ _).down rx (d (z x))) dy
  exact ne (Subtype.ext (Subtype.ext ((repEq x.val).symm.trans (e.trans (repEq y.val)))))

end SingularProduct
