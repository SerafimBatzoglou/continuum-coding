import OmegaAD.Family

/-! New subsets of ω₁ need not be ground sets. These tests run below each
condition of a preorder in Paper I's regular open algebra. -/
noncomputable section
namespace OmegaAD.Forcing
open Cardinal Set Continuum Value SmallName
abbrev Name (P : Type) [Preorder P] := I → Value P
variable {P : Type} [Preorder P] {p q r : P} {A B : Name P}
  {L : Layout} {on : Bool} {e : Table}

def check (P : Type) [Preorder P] (X : Bits) : Name P := fun i => Value.const P (i ∈ X)
def Read (L : Layout) (A : Name P) : Name P := fun a => ⨆ i, A (L.mark (a,i,true))
def Same (A B : Name P) (p : P) : Prop :=
  ∀ q ≤ p, ∀ i, (A i).atCond q ↔ (B i).atCond q
def Equal (A B : Name P) : Value P :=
  ⨅ i, ((A i)ᶜ ⊔ B i) ⊓ ((B i)ᶜ ⊔ A i)

theorem eq_at : (Equal A B).atCond p ↔ Same A B p := by
  simp only [Equal,all_at,inf_at,imp_at]
  exact ⟨fun h s k i => ⟨(h i).1 s k,(h i).2 s k⟩,
    fun h i => ⟨fun s k => (h s k i).mp,fun s k => (h s k i).mpr⟩⟩

theorem read_check (X : Bits) (a : I) :
    (Read L (check P X) a).atCond p ↔ a ∈ L.read X := by
  rw [Read,some_at]
  constructor
  · intro h
    obtain ⟨_,_,i,hi⟩ := h p le_rfl
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩ t _
    exact ⟨t,le_rfl,i,hi⟩

def Initial (A : Name P) (w : Bits) (a : I) (p : P) : Prop :=
  ∀ j < a, ∀ q ≤ p, (A j).atCond q ↔ j ∈ w

structure Scan (L : Layout) (on : Bool) (e : Table) (A : Name P) (p : P) : Prop where
  total : ∀ q ≤ p, ∀ a, ∃ r ≤ q, ∃ i t, (A (L.mark (a,i,t))).atCond r
  control : ∀ q ≤ p, ∀ a i t, (A (L.mark (a,i,t))).atCond q →
    e.len i a ∧ Initial (Read L A) (e.word i) a q ∧
    ∀ r ≤ q, (Read L A a).atCond r ↔ t = true
  off : ∀ q ≤ p, ∀ x, x ∉ range L.mark → ((A x).atCond q ↔
    on = true ∧ x ∈ L.zone ∧ Initial (Read L A) (e.guess x) x q)

theorem Scan.down (h : Scan L on e A p) (k : q ≤ p) : Scan L on e A q :=
  ⟨fun s l => h.total s (l.trans k),fun s l => h.control s (l.trans k),
    fun s l => h.off s (l.trans k)⟩

theorem check_scan {X : Bits} (h : L.Test on e X) : Scan L on e (check P X) p := by
  constructor
  · intro s _ a
    obtain ⟨⟨i,t⟩,hi,_⟩ := h.total a
    exact ⟨s,le_rfl,i,t,hi⟩
  · intro s _ a i t hi
    obtain ⟨len,hit⟩ := h.hit a i t hi
    refine ⟨len,fun j l _ _ => (read_check _ _).trans (hit j l).symm,?_⟩
    intro r _
    rw [read_check]
    constructor
    · rintro ⟨k,hk⟩
      exact congrArg Prod.snd ((h.total a).unique (show L.row X a (i,t) from hi)
        (show L.row X a (k,true) from hk))
    · rintro rfl
      exact ⟨i,hi⟩
  · intro s _ x hx
    change x ∈ X ↔ _
    rw [h.off _ hx]
    exact ⟨fun ⟨m,c,g⟩ => ⟨m,c,fun j l _ _ => (read_check _ _).trans (g j l).symm⟩,
      fun ⟨m,c,g⟩ => ⟨m,c,fun j l => ((read_check _ _).symm.trans (g j l s le_rfl)).symm⟩⟩

theorem Scan.cofinal (h : Scan L on e A p) (i : I) :
    (⨆ j : Ici i, A j.val).atCond p := by
  apply (some_at ..).mpr
  intro q qp
  choose r rq k t hit using fun a => h.total q qp a
  have hi : Function.Injective (fun a => L.mark (a,k a,t a)) :=
    fun _ _ eq => congrArg Prod.fst (L.mark.injective eq)
  obtain ⟨a,ha⟩ := longRange hi i
  exact ⟨r a,rq a,⟨_,ha⟩,hit a⟩

theorem Scan.forced_subset (h : Scan L on e A p) (k : Scan L on e B p)
    (u : e.Single) (same : Same (Read L A) (Read L B) p)
    (s : P) (sp : s ≤ p) (x : I) (hx : (A x).atCond s) : (B x).atCond s := by
  by_cases m : x ∈ range L.mark
  · obtain ⟨⟨a,i,t⟩,rfl⟩ := m
    obtain ⟨len,ag,bit⟩ := h.control _ sp _ _ _ hx
    apply Value.regular
    intro r rs
    obtain ⟨v,vr,j,b,hb⟩ := k.total r (rs.trans sp) a
    have vs := vr.trans rs
    have vp := vs.trans sp
    obtain ⟨lj,aj,bj⟩ := k.control v vp _ _ _ hb
    have ij := u (e.word i) a i j ⟨len,fun _ _ => Iff.rfl⟩
      ⟨lj,fun d l => (aj d l v le_rfl).symm.trans
        ((same v vp d).symm.trans (ag d l v vs))⟩
    have tb : t = true ↔ b = true :=
      (bit v vs).symm.trans ((same v vp a).trans (bj v le_rfl))
    have be : t = b := by cases t <;> cases b <;> simp_all
    subst j
    subst b
    exact ⟨v,vr,hb⟩
  · obtain ⟨eq,z,ag⟩ := (h.off s sp x m).mp hx
    exact (k.off s sp x m).mpr ⟨eq,z,fun j l t ts =>
      (same t (ts.trans sp) j).symm.trans (ag j l t ts)⟩

theorem Scan.same (h : Scan L on e A p) (k : Scan L on e B p)
    (u : e.Single) (same : Same (Read L A) (Read L B) p) : Same A B p :=
  fun s l x => ⟨h.forced_subset k u same s l x,
    k.forced_subset h u (fun t a i => (same t a i).symm) s l x⟩

theorem force_difference (ne : ¬Same A B p) :
    ∃ q ≤ p, ∃ i, ∀ r ≤ q, ¬ ((A i).atCond r ↔ (B i).atCond r) := by
  by_contra! h
  apply ne
  intro s sp i
  constructor
  · intro a
    apply Value.regular
    intro t ts
    obtain ⟨r,rt,hr⟩ := h t (ts.trans sp) i
    exact ⟨r,rt,hr.mp ((A i).down (rt.trans ts) a)⟩
  · intro b
    apply Value.regular
    intro t ts
    obtain ⟨r,rt,hr⟩ := h t (ts.trans sp) i
    exact ⟨r,rt,hr.mpr ((B i).down (rt.trans ts) b)⟩

end OmegaAD.Forcing
