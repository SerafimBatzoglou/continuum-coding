import CollapseProofInduction

/-! # Extensional collapse for arbitrary Boolean-valued relations -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values.CollapseProof
open Value SmallName SmallName.Internal bSet BooleanTest.Game
open Iteration.Final (Same)
variable {P I : Type} [Preorder P] {p q : P} {R : I → I → Value P}

variable [Nonempty P] {i j : I} {x y : Obj P}

/-- A local correspondence between predecessors of an index and
members of a name, allowing further refinement in both directions. -/
structure MatchAt (R : I → I → Value P) (G : I → Obj P → P → Prop)
    (i : I) (x : Obj P) (p : P) : Prop where
  into : ∀ j q, q ≤ p → (R j i).atCond q →
    ∃ r ≤ q, ∃ y, G j y r ∧ (y ∈ᴮ x).atCond r
  onto : ∀ y : Obj P, ∀ q ≤ p, (y ∈ᴮ x).atCond q →
    ∃ r ≤ q, ∃ j z, G j z r ∧ (R j i).atCond r ∧ (y =ᴮ z).atCond r

theorem MatchAt.mono {G H : I → Obj P → P → Prop}
    (a : MatchAt R G i x p) (m : ∀ k z r, G k z r → H k z r) :
    MatchAt R H i x p := by
  constructor
  · intro j q l h
    obtain ⟨r,b,y,g,w⟩ := a.into j q l h
    exact ⟨r,b,y,m _ _ _ g,w⟩
  · intro y q l h
    obtain ⟨r,b,j,z,g,w,e⟩ := a.onto y q l h
    exact ⟨r,b,j,z,m _ _ _ g,w,e⟩

/-- A representation at one root. The witnessing correspondence may
have many roots. Coherence is proved below using Boolean induction. -/
def Chart (R : I → I → Value P) (i : I) (x : Obj P) (p : P) :=
  ∃ G : I → Obj P → P → Prop, (∀ k z r, G k z r → MatchAt R G k z r) ∧ G i x p

theorem Chart.matching (h : Chart R i x p) : MatchAt R (Chart R) i x p := by
  obtain ⟨G,m,a⟩ := h
  exact (m _ _ _ a).mono fun _ _ _ b => ⟨G,m,b⟩

theorem chart_of_match (h : MatchAt R (Chart R) i x p) : Chart R i x p := by
  let G := fun k z r => Chart R k z r ∨ (k = i ∧ z = x ∧ r = p)
  refine ⟨G,?_,Or.inr ⟨rfl,rfl,rfl⟩⟩
  intro k z r a
  rcases a with a|⟨rfl,rfl,rfl⟩
  · exact a.matching.mono fun _ _ _ b => Or.inl b
  · exact h.mono fun _ _ _ b => Or.inl b

theorem Chart.down (h : Chart R i x p) (l : q ≤ p) : Chart R i x q :=
  chart_of_match ⟨fun k r d => h.matching.into k r (d.trans l),
    fun y r d => h.matching.onto y r (d.trans l)⟩

theorem of_realization {g : I → Obj P} (h : RealizesRelation p R g) (i : I) :
    Chart R i (g i) p := by
  let G := fun k z r => r ≤ p ∧ z = g k
  refine ⟨G,?_,le_rfl,rfl⟩
  rintro k z r ⟨d,rfl⟩
  constructor
  · intro j q l a
    exact ⟨q,le_rfl,g j,⟨l.trans d,rfl⟩,(h.rel _ _ _ (l.trans d)).mp a⟩
  · intro y q l a
    have mem := h.tr _ _ _ (l.trans d) (family_entry g k q) a
    obtain ⟨s,e,j,w⟩ := (family_mem ..).mp mem q le_rfl
    have sp := e.trans (l.trans d)
    exact ⟨s,e,j,g j,⟨sp,rfl⟩,(h.rel j k s sp).mpr
      (mem_subst w (eq_refl _ _) (Value.down _ e a)),w⟩

/-- Coherence at a fixed first index simultaneously controls all other
indices, since extensionality compares both predecessor sets. -/
def Coherent (R : I → I → Value P) (i : I) (p : P) :=
  ∀ q ≤ p, ∀ j x y, Chart R i x q → Chart R j y q →
    ((x =ᴮ y).atCond q ↔ i = j)

theorem coherent (well : FoundedAt p R) (ext : ExtensionalAt p R) :
    ∀ i q, q ≤ p → Coherent R i q := by
  apply inductionAt well
  · exact fun _ _ _ l h r e => h r (e.trans l)
  · intro i q _ h r l j x y a b
    constructor
    · intro e
      obtain ⟨s,d,v⟩ := h r l
      exact (v _ le_rfl j x y (a.down d) (b.down d)).mp (Value.down _ d e)
    · intro e
      apply Value.regular
      intro s d
      obtain ⟨t,k,v⟩ := h s (d.trans l)
      exact ⟨t,k,(v _ le_rfl j x y (a.down (k.trans d)) (b.down (k.trans d))).mpr e⟩
  intro i q b ih r l j x y a c
  constructor
  · intro eq
    apply ext r (l.trans b) i j
    have transfer (u v k : I) (s : P) (d : s ≤ r) (side : u = i ∨ v = i)
        (x y : Obj P) (m : Chart R u x r) (n : Chart R v y r)
        (e : (x =ᴮ y).atCond r) (h : (R k u).atCond s) : (R k v).atCond s := by
      apply Value.regular
      intro t f
      obtain ⟨o,g,z,hz,mem⟩ := m.matching.into k t (f.trans d) (Value.down _ f h)
      have or' := g.trans (f.trans d)
      obtain ⟨w,hwo,k',z',hz',edge,z_eq⟩ := n.matching.onto z o or'
        (mem_subst (eq_refl _ _) (Value.down _ or' e) mem)
      have wq := hwo.trans (or'.trans l)
      have same : k = k' := by
        rcases side with rfl|rfl
        · exact (ih k w wq (Value.down _ (hwo.trans (g.trans f)) h)
            w le_rfl _ _ _ (hz.down hwo) hz').mp z_eq
        · exact ((ih k' w wq edge w le_rfl _ _ _ hz' (hz.down hwo)).mp (eq_flip z_eq)).symm
      exact ⟨w,hwo.trans g,same.symm ▸ edge⟩
    exact fun k s d => ⟨transfer i j k s d (Or.inl rfl) x y a c eq,
      transfer j i k s d (Or.inr rfl) y x c a (eq_flip eq)⟩
  · rintro rfl
    apply (Internal.eq_iff ..).mpr
    intro z s d
    have transfer (x y : Obj P) (a : Chart R i x r) (c : Chart R i y r)
        (h : (z ∈ᴮ x).atCond s) : (z ∈ᴮ y).atCond s := by
      apply Value.regular
      intro t f
      obtain ⟨o,g,k,u,hu,edge,e⟩ := a.matching.onto z t (f.trans d) (Value.down _ f h)
      have or' := g.trans (f.trans d)
      obtain ⟨w,hwo,v,hv,mem⟩ := c.matching.into k o or' edge
      have eq := (ih k o (or'.trans l) edge w hwo k u v (hu.down hwo) hv).mpr rfl
      exact ⟨w,hwo.trans g,mem_subst (eq_flip (eq_trans (Value.down _ hwo e) eq))
        (eq_refl _ _) mem⟩
    exact ⟨transfer x y a c,transfer y x c a⟩

/-- A name for all predecessors. Only a set of choices indexed by
(index, condition) is used, even though the candidate names have no
a priori rank bound. -/
theorem assemble (R : I → I → Value P) (i : I) (q : P)
    (ih : ∀ j r, r ≤ q → (R j i).atCond r →
      dense r (fun s => ∃ z, Chart R j z s)) :
    ∃ x, Chart R i x q := by
  let A := {a : I × P // a.2 ≤ q ∧ (R a.1 i).atCond a.2 ∧ ∃ y, Chart R a.1 y a.2}
  choose u charts using fun a : A => a.property.2.2
  let x : Obj P := bSet.mk A u (fun a => cone a.val.2)
  refine ⟨x,chart_of_match ?_⟩
  constructor
  · intro j r l h
    obtain ⟨s,d,w⟩ := ih j r l h r le_rfl
    let a : A := ⟨(j,s),d.trans l,Value.down _ d h,w⟩
    exact ⟨s,d,u a,charts a,entry_mem x a (le_cone.mp le_rfl)⟩
  · intro y r _ h
    obtain ⟨s,d,a,w,e⟩ := (raw_member ..).mp h r le_rfl
    change A at a
    change (cone a.val.2).atCond s at w
    obtain ⟨t,l,m⟩ := w s le_rfl
    exact ⟨t,l.trans d,a.val.1,u a,(charts a).down m,Value.down _ m a.property.2.1,
      Value.down _ l e⟩

theorem represented (well : FoundedAt p R) : ∀ i, ∃ x, Chart R i x p := by
  let C (i : I) := close (fun q => ∃ x, Chart R i x q)
  have all : ∀ i q, q ≤ p → (C i).atCond q := by
    refine inductionAt well (fun i => (C i).atCond) (fun i _ _ l => (C i).down l)
      (fun i _ _ h => (C i).regular h) ?_
    intro i q _ ih r l
    exact ⟨r,le_rfl,assemble R i r (fun j s d => ih j s (d.trans l))⟩
  exact fun i => assemble R i p (fun j r l _ => all j r l)

theorem realizes (well : FoundedAt p R) (ext : ExtensionalAt p R)
    {g : I → Obj P} (m : ∀ i, Chart R i (g i) p) : RealizesRelation p R g := by
  have agree := coherent well ext
  constructor
  · exact fun i j r l => (agree i p le_rfl r l j _ _ ((m i).down l) ((m j).down l)).mp
  · intro x y q l a h
    apply (family_mem ..).mpr
    intro r d
    obtain ⟨s,k,i,e⟩ := (family_mem ..).mp a r d
    have sp := k.trans (d.trans l)
    obtain ⟨t,o,j,z,hz,_,eq⟩ := (m i).matching.onto y s sp
      (mem_subst (eq_refl _ _) e (Value.down _ (k.trans d) h))
    have tp := o.trans sp
    exact ⟨t,o.trans k,j,eq_trans eq
      ((agree j p le_rfl t tp j _ _ hz ((m j).down tp)).mpr rfl)⟩
  · intro i j q l
    constructor
    · intro h
      apply Value.regular
      intro r d
      obtain ⟨s,k,z,hz,w⟩ := (m j).matching.into i r (d.trans l) (Value.down _ d h)
      have sp := k.trans (d.trans l)
      have e := (agree i p le_rfl s sp i _ _ hz ((m i).down sp)).mpr rfl
      exact ⟨s,k,mem_subst e (eq_refl _ _) w⟩
    · intro h
      apply Value.regular
      intro r d
      obtain ⟨s,k,t,z,hz,w,e⟩ := (m j).matching.onto (g i) r (d.trans l) (Value.down _ d h)
      have sp := k.trans (d.trans l)
      have same := (agree i p le_rfl s sp t _ _ ((m i).down sp) hz).mp e
      exact ⟨s,k,same.symm ▸ w⟩

/-- Exact Mostowski collapse theorem for the named-relation interface. -/
theorem result : Jech615 := by
  constructor
  · intro P _ _ I p R well ext
    choose g m using represented well
    have h := realizes well ext m
    exact fun q l => ⟨q,le_rfl,g,h.mono l⟩
  · intro P _ _ I p R well ext g h a b i
    exact (coherent well ext i p le_rfl p le_rfl i _ _
      (of_realization a i) (of_realization b i)).mpr rfl

end Continuum.FiniteHeight.Values.CollapseProof
end
