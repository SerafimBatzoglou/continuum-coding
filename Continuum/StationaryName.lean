module

public import Continuum.IterationPrefix
public import Continuum.ClubSyntax

/-! # The stationarity tag under a complete prefix inclusion

The only outside input here is the ground club theorem of Jech, Stationary
Sets, Handbook of Set Theory (2010), Theorem 1.13(a). We use the local
conclusion below a strengthening, not a uniform ground club at the top.
-/

@[expose] public section
noncomputable section
namespace Continuum.StationaryName
open Cardinal Set Value BooleanTest

variable {ρ : Cardinal.{0}} {P Q : Type} [Preorder P] [Preorder Q]

abbrev Name (ρ : Cardinal.{0}) (P : Type) [Preorder P] := Index ρ → Value P

/-- The two clauses of Language.club_iff in forcing form. -/
def ClubAt (c : Name ρ P) (p : P) : Prop :=
  (∀ i, (⨆ j : Ici i, c j.val).atCond p) ∧
  ∀ q ≤ p, ∀ i, (⨆ j : Iio i, c j.val).atCond q →
    (∀ j < i, (⨆ k : Ioo j i, c k.val).atCond q) → (c i).atCond q

def StationaryAt (x : Name ρ P) (p : P) : Prop :=
  ∀ q ≤ p, ∀ c : Name ρ P, ClubAt c q → (⨆ i, x i ⊓ c i).atCond q

/-- Theorem 1.13(a), in the Boolean name convention. -/
def Jech113a : Prop :=
  ∀ (κ : Cardinal.{0}), RegularHeight κ →
    ∀ (R : Type) [Preorder R], ChainCondition κ R →
      ∀ (c : Name κ R) (p : R), ClubAt c p →
        ∃ q ≤ p, ∃ D : Set (Index κ), IsClub D ∧ ∀ i ∈ D, (c i).atCond q

theorem chain (reg : RegularHeight ρ) (ccc : CCC P) : ChainCondition ρ P := by
  intro f
  apply (ChainCondition.ccc_iff.mpr ccc).many f
  rw [show #(Index ρ) = ρ from mk_ord_toType _,← succ_aleph0]
  exact Order.succ_le_iff.mpr reg.unct

theorem ClubAt.down {c : Name ρ P} {p q : P} (h : ClubAt c p) (l : q ≤ p) :
    ClubAt c q :=
  ⟨fun i => Value.down _ l (h.1 i),fun t k => h.2 t (k.trans l)⟩

theorem ground {D : Set (Index ρ)} (h : IsClub D) (p : P) :
    ClubAt (fun i => Value.const P (i ∈ D)) p := by
  obtain ⟨unb,cl⟩ := (Language.club_iff D).mp h
  constructor
  · intro i
    obtain ⟨j,l,m⟩ := unb i
    exact (some_at ..).mpr fun q _ => ⟨q,le_rfl,⟨j,le_of_not_gt l⟩,m⟩
  · intro q _ i nonempty approach
    obtain ⟨_,_,j,m⟩ := (some_at ..).mp nonempty q le_rfl
    refine cl i ⟨⟨j.val,j.property,m⟩,?_⟩
    intro k l
    obtain ⟨_,_,w,v⟩ := (some_at ..).mp (approach k l) q le_rfl
    exact ⟨w.val,w.property.1,w.property.2,v⟩

def tag (x : Name ρ P) : Value P :=
  ⨅ D : {s : Set (Index ρ) // IsClub s}, ⨆ i : D.val, x i.val

theorem tag_iff_cc (club : Jech113a) (reg : RegularHeight ρ) (cc : ChainCondition ρ P)
    (x : Name ρ P) (p : P) : (tag x).atCond p ↔ StationaryAt x p := by
  rw [tag,all_at]
  constructor
  · intro h q qp c hc
    apply (some_at ..).mpr
    intro r rq
    obtain ⟨s,sr,D,hd,sub⟩ := club ρ reg P cc c r (hc.down rq)
    obtain ⟨t,ts,i,m⟩ := (some_at ..).mp (h ⟨D,hd⟩) s (sr.trans (rq.trans qp))
    exact ⟨t,ts.trans sr,i.val,m,(c i.val).down ts (sub _ i.property)⟩
  · intro h D
    apply (some_at ..).mpr
    intro q qp
    obtain ⟨r,rq,i,m,n⟩ := (some_at ..).mp (h p le_rfl _ (ground D.property p)) q qp
    exact ⟨r,rq,⟨i,n⟩,m⟩

theorem tag_iff (club : Jech113a) (reg : RegularHeight ρ) (ccc : CCC P)
    (x : Name ρ P) (p : P) : (tag x).atCond p ↔ StationaryAt x p :=
  tag_iff_cc club reg (chain reg ccc) x p

theorem pull_tag (π : Projection Q P) (x : Name ρ P) :
    pull π (tag x) = tag (fun i => pull π (x i)) := by
  unfold tag
  rw [pull_meet]
  exact iInf_congr fun _ => pull_join _ _

/-- Both outcomes of the prefix decision agree with the full test. -/
theorem preserved (club : Jech113a) (reg : RegularHeight ρ)
    (source : CCC P) (target : CCC Q) (π : Projection Q P) (x : Name ρ P) (q : Q) :
    StationaryAt x (π.proj q) ↔ StationaryAt (fun i => pull π (x i)) q := by
  rw [← tag_iff club reg source,← tag_iff club reg target,← pull_tag]
  rfl

end Continuum.StationaryName
end
