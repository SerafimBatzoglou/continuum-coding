import OmegaAD.RowValue

/-! Reduction to the tree construction, below arbitrary conditions and with
no restriction to ground inputs. This is an intermediate theorem. -/
noncomputable section
namespace OmegaAD.Forcing
open Continuum StationaryName Preparation Pattern Cardinal Set Value
variable {P : Type} [Preorder P] {p : P} {A : Name P} {e : Table} {on : Bool}

theorem cc_up (cc : ChainCondition ℵ₁ P) : ChainCondition (Order.succ ℵ₁) P :=
  fun f => cc.many f ((Order.le_succ _).trans_eq (mk_ord_toType _).symm)

theorem cp_cc (cc : ChainCondition ℵ₁ P) : ClosurePoints ℵ₁ P := by
  intro U small D single p b
  have bounded (i : I) (u : U) :
      ∃ a : I, ∀ j r, D u i j r → j < a := by
    let X : Bits := {j | ∃ r, D u i j r}
    choose r hr using fun j : X => j.property
    have h : #X < ℵ₁ := by
      by_contra! g
      obtain ⟨j,k,e,w⟩ := cc.many r g
      exact e (Subtype.ext (single u i _ _ _ _ (hr j) (hr k) w))
    obtain ⟨a,ha⟩ := smallBound h Subtype.val
    exact ⟨a,fun j t l => ha ⟨j,t,l⟩⟩
  choose f hf using bounded
  choose g hg using fun i => smallBound small (f i)
  obtain ⟨a,h,ba⟩ := (regular_mu.closed_points g).isCofinal (inc b)
  exact ⟨p,le_rfl,a,inc_le.mp ba,fun u i hi j r _ w =>
    (hf i u j r w).trans ((hg i u).trans (h i hi))⟩

abbrev Predicate (P : Type) [Preorder P] := Name P → Value P

def familyValue (V : Predicate P) (on : Bool) (A : Name P) : Value P :=
  V (fromRows A) ⊓ (Rows on A ⊓ (if on then Stat A else ⊤))

/-- Obligations for the concrete validity predicate. The target is the actual
column of a valid certificate. The comparison is via finite sets of supports,
and does not assert identity of the columns or of any tables. -/
structure Comparison (V : Predicate P) (e : Table) : Prop where
  witness : ∃ C, V (check P C) = ⊤
  frames : ∀ C p, (V C).atCond p → ∃ F : Frame P p,
    F.base = source e ∧ ReadsColumn C F.target p ∧ Coded p F.target slot

variable {V : Predicate P}

theorem Comparison.interpret (H : Comparison V e) (cp : ClosurePoints ℵ₁ P)
    {C : Name P} (ok : (V C).atCond p) : Interprets C e p := by
  obtain ⟨F,h,t,c⟩ := H.frames C p ok
  exact read_unique cp F h t c

theorem Comparison.scan (H : Comparison V e) (cp : ClosurePoints ℵ₁ P)
    (ok : (familyValue V on A).atCond p) : Scan coords on e A p :=
  (rows_at (H.interpret cp ok.1)).mp ok.2.1

theorem Comparison.member (H : Comparison V e) (cp : ClosurePoints ℵ₁ P)
    (s : e.Single) (all : ∀ z, e.Covers z) {C : Bits} (ok : V (check P C) = ⊤)
    (b : Bits) (stat : on = true →
      Stat (check P (coords.Build on e (Tracks C b))) = ⊤) :
    familyValue V on (check P (coords.Build on e (Tracks C b))) = ⊤ := by
  apply Value.ext
  intro p
  refine iff_of_true ?_ trivial
  have good : (V (fromRows (check P (coords.Build on e (Tracks C b))))).atCond p := by
    rw [cert_eq C b (all _) on,ok]
    trivial
  refine ⟨good,(rows_at (H.interpret cp good)).mpr
    (check_scan (Layout.build_test s (all _))),?_⟩
  split
  · rw [stat ‹_›]; trivial
  · trivial

def Result (V : Predicate P) : Prop :=
  (∀ on, AD (familyValue V on) = ⊤ ∧ Full (familyValue V on)) ∧
  AllStat (familyValue V true) = ⊤

theorem Comparison.reduce (H : Comparison V e) (cp : ClosurePoints ℵ₁ P)
    (s : e.Single) (all : ∀ z, e.Covers z) (g : Diamond e.guess)
    (cc : ChainCondition (Order.succ ℵ₁) P) (sz : DenseSize Lambda P) (pres : Preserves P) :
    Result V := by
  obtain ⟨C,ok⟩ := H.witness
  constructor
  · intro on
    refine ⟨ad_top (L := coords) (on := on) s (fun _ _ h => H.scan cp h),
      full_tracks (C := C) (on := on) cc sz all ?_⟩
    intro b
    apply H.member cp s all ok
    rintro rfl
    exact ground_tracks_stationary pres g C b
  · exact allStat_top fun _ _ h => stat_at.mp h.2.2

theorem Comparison.ccc (H : Comparison V e) (s : e.Single) (all : ∀ z, e.Covers z)
    (g : Diamond e.guess) (cc : ChainCondition ℵ₁ P) (sz : DenseSize Lambda P) :
    Result V := H.reduce (cp_cc cc) s all g (cc_up cc) sz (preserves_cc cc)
end OmegaAD.Forcing
