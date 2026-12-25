module

public import Continuum.Sealing
public import Continuum.BooleanLaws

/-! # Boolean names for the generic family and its full products -/

@[expose] public section
noncomputable section
namespace Continuum.Sealing.J
open Cardinal Set Stem Value

variable {θ ρ : Cardinal.{0}} {I K V : Type} {A : Arithmetic θ ρ}
  {u : Set I} {p : J A I}

/-- Decide an arbitrary short sequence of ground objects simultaneously. -/
theorem meet (small : #K < ρ) (D : K → J A I → Prop)
    (dense : ∀ k q, q ≤ p → ∃ r ≤ q, D k r)
    (down : ∀ k r q, r ≤ q → D k q → D k r) :
    ∃ q ≤ p, ∀ k, D k q := by
  obtain ⟨e⟩ := (le_def _ _).mp ((A.small small).trans_eq (mk_ord_toType _).symm)
  have cl : ShortClosed θ (J A I) :=
    fun i _ anti => lower _ ((Index.small i).trans A.lt) anti.directed_ge
  let E (i : Index θ) (q : J A I) := ∀ k, e k = i → D k q
  have step (i q) (l : q ≤ p) : ∃ r ≤ q, E i r := by
    by_cases h : ∃ k, e k = i
    · obtain ⟨k,rfl⟩ := h
      obtain ⟨r,le,d⟩ := dense k q l
      exact ⟨r,le,fun j eq => (e.injective eq).symm ▸ d⟩
    · exact ⟨q,le_rfl,fun k eq => (h ⟨k,eq⟩).elim⟩
  obtain ⟨f,anti,ok⟩ := cl.sequence p E step
  obtain ⟨q,l⟩ := lower f ((mk_ord_toType _).trans_lt A.lt) anti.directed_ge
  obtain ⟨o⟩ := Index.nonempty A.reg.aleph0_le
  exact ⟨q,(l o).trans (ok o).1,fun k => down k _ _ (l (e k)) ((ok (e k)).2 k rfl)⟩

theorem decide_all (small : #K < ρ) (X : K → V → Value (J A I))
    (total : ∀ k, (⨆ v, X k v).atCond p) :
    ∃ q ≤ p, ∃ v : K → V, ∀ k, (X k (v k)).atCond q := by
  obtain ⟨q,l,h⟩ := meet (p := p) small (fun k r => ∃ v, (X k v).atCond r)
    (fun k => (some_at ..).mp (total k)) (by
      rintro k r s le ⟨v,m⟩
      exact ⟨v,(X k v).down le m⟩)
  choose v hv using h
  exact ⟨q,l,v,hv⟩

def tree (A : Arithmetic θ ρ) (i : I) (s : Stem ρ) : Value (J A I) :=
  Value.close fun p => s ∈ (p.val i).body

theorem member {i : I} {s : Stem ρ} (m : s ∈ (p.val i).body) :
    (tree A i s).atCond p := fun q l => ⟨q,le_rfl,Approx.keeps (l i) m⟩

theorem decided {i : I} {s : Stem ρ} (l : s.ht ≤ (p.val i).height) :
    (tree A i s).atCond p ↔ s ∈ (p.val i).body := by
  refine ⟨fun m => ?_,member⟩
  obtain ⟨q,h,hq⟩ := m p le_rfl
  exact ((h i).2 _ l).mp hq

theorem tall (p : J A I) (i : I) (b : Index ρ) :
    ∃ q ≤ p, b < (q.val i).height := by
  obtain ⟨q,l,h,lt,eq⟩ := p.display (u := {i}) (by
    rw [mk_singleton]; exact one_lt_aleph0.trans A.high.unct) b
  exact ⟨q,l,lt.trans_eq (eq ⟨i,rfl⟩).symm⟩

/-- The whole level is decided at once, with the stated cardinal bound. -/
theorem level (p : J A I) (i : I) (h : Index ρ) :
    ∃ q ≤ p, ∃ L : Set (Stem ρ), L.Nonempty ∧ #L ≤ θ ∧
      ∀ r ≤ q, ∀ s, s ∈ L ↔ s.ht = h ∧ (tree A i s).atCond r := by
  obtain ⟨q,l,lt⟩ := p.tall i h
  let L := {s ∈ (q.val i).body | s.ht = h}
  obtain ⟨x,hx⟩ := (q.val i).inhabited
  have sz : #L ≤ θ := (mk_le_mk_of_subset (show L ⊆ (q.val i).body from
    fun _ m => m.1)).trans (Approx.body_size A.reg A.eq _)
  refine ⟨q,l,L,⟨_,Approx.project hx lt.le,rfl⟩,sz,?_⟩
  intro r le s
  constructor
  · exact fun m => ⟨m.2,member (Approx.keeps (le i) m.1)⟩
  · rintro ⟨e,m⟩
    have a := e.le.trans lt.le
    exact ⟨((le i).2 _ a).mp ((decided (a.trans (le i).1)).mp m),e⟩

/-- Entry names need only be total and supported on the named trees.
The conclusion finds a common extension in the full product. -/
theorem full_cc (small : #u < θ)
    (X : Index ρ → u → Stem ρ → Value (J A I))
    (total : ∀ j i, (⨆ s, X j i s).atCond p)
    (valid : ∀ j i s q, q ≤ p → (X j i s).atCond q → (tree A i.val s).atCond q) :
    ∃ q ≤ p, ∃ j k, j ≠ k ∧ ∃ x y z : u → Stem ρ, z ≤ x ∧ z ≤ y ∧
      ∀ i, (X j i (x i)).atCond q ∧ (X k i (y i)).atCond q ∧
        (tree A i.val (z i)).atCond q := by
  by_contra bad
  let D (j) (x : u → Stem ρ) (q : J A I) :=
    q ≤ p ∧ Present u q x ∧ ∀ i, (X j i (x i)).atCond q
  apply Decisions.impossible (u := u) (p₀ := p) ⟨D,?_,fun d => d.2.1,?_⟩ small
  · intro j q le
    have tot (i) := (⨆ s, X j i s).down le (total j i)
    obtain ⟨v,l,x,h⟩ := decide_all (small.trans A.lt) _ tot
    have m (i) := valid j i _ v (l.trans le) (h i)
    obtain ⟨w,d,a⟩ := meet (p := v) (small.trans A.lt)
      (fun i r => x i ∈ (r.val i.val).body) (fun i => m i)
      (fun i _ _ e => Approx.keeps (e i.val))
    exact ⟨w,d.trans l,x,d.trans (l.trans le),a,fun i => (X j i _).down d (h i)⟩
  · rintro j k x y q r ⟨l,a,b⟩ ⟨_,c,d⟩ ⟨v,h,g⟩ ⟨w,wx,wy⟩
    by_contra ne
    choose z mem zx zy using fun i => common (Approx.keeps (h _) (a i))
      (Approx.keeps (g _) (c i)) ⟨w i,wx i,wy i⟩
    exact bad ⟨v,h.trans l,j,k,ne,x,y,z,zx,zy,fun i =>
      ⟨(X j i _).down h (b i),(X k i _).down g (d i),member (mem i)⟩⟩

theorem initial (p : J A I) (i : I) (h : Index ρ) :
    ∃ q ≤ p, ∃ a : Approx θ ρ, h ≤ a.height ∧
      ∀ r ≤ q, ∀ s : Stem ρ, s.ht ≤ h → ((tree A i s).atCond r ↔ s ∈ a.body) := by
  obtain ⟨q,l,lt⟩ := p.tall i h
  refine ⟨q,l,q.val i,lt.le,fun r le s hs => ?_⟩
  have b := hs.trans lt.le
  exact (decided (b.trans (le i).1)).trans ((le i).2 s b)

/-- Closure for names, including chains first presented in the extension. -/
theorem node_closed (small : #K < θ) (i : I)
    (X : K → Stem ρ → Value (J A I)) (total : ∀ j, (⨆ s, X j s).atCond p)
    (valid : ∀ j s q, q ≤ p → (X j s).atCond q → (tree A i s).atCond q)
    (chain : ∀ j k s t q, q ≤ p → (X j s).atCond q → (X k t).atCond q → Compatible s t) :
    ∃ q ≤ p, ∃ x : K → Stem ρ, ∃ z, (tree A i z).atCond q ∧
      ∀ j, (X j (x j)).atCond q ∧ z ≤ x j := by
  obtain ⟨v,l,x,h⟩ := decide_all (small.trans A.lt) X total
  obtain ⟨w,d,a⟩ := meet (p := v) (small.trans A.lt)
    (fun j r => x j ∈ (r.val i).body) (fun j => valid _ _ _ l (h j))
    (fun j _ _ e => Approx.keeps (e i))
  have ch : Chain (range x) := by
    rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ e
    obtain ⟨_,u,b⟩ := chain j k _ _ _ l (h j) (h k)
    exact u.2.compare b.2 e
  obtain ⟨y,hy,f⟩ := (w.val i).closed _ (mk_range_le.trans_lt small) ch
    (by rintro _ ⟨j,rfl⟩; exact a j)
  exact ⟨w,d.trans l,x,_,member (Approx.project hy le_rfl),fun j =>
    ⟨(X j _).down d (h j),(f _ (mem_range_self j)).above (a j).1⟩⟩

end Continuum.Sealing.J
end
