module

public import Continuum.TestValues
public import Continuum.SplitPreservation
public import Continuum.FinalIteration

/-! # Recovering the key and the exact outputs on every cone

The tests use positive witnesses on one of two sides. The competing
key, subset of K and proposed stationarity bit are all Boolean names.
-/

@[expose] public section
noncomputable section
namespace Continuum.Iteration.Final
open Cardinal Value BooleanTest Blocks StationaryName
open FiniteHeight (Points)
open FiniteHeight.Tower.Syntax (mu)

variable {P : Type} [Preorder P] {p : P} {ρ : Cardinal.{0}}

def reads (x : Value P) (hit : Bool → Value P) := ⨆ b, lit x b ⊓ hit b

def Same (p : P) (x y : Value P) := ∀ q ≤ p, x.atCond q ↔ y.atCond q

theorem reads_iff (x y : Value P) :
    (reads x (lit y)).atCond p ↔ Same p x y := by
  rw [reads,some_at]
  constructor
  · intro h q l
    constructor
    · intro a
      apply y.regular
      intro r rq
      obtain ⟨s,sr,b,m,n⟩ := h r (rq.trans l)
      cases b
      · exact (m s le_rfl (x.down (sr.trans rq) a)).elim
      · exact ⟨s,sr,n⟩
    · intro a
      apply x.regular
      intro r rq
      obtain ⟨s,sr,b,m,n⟩ := h r (rq.trans l)
      cases b
      · exact (n s le_rfl (y.down (sr.trans rq) a)).elim
      · exact ⟨s,sr,m⟩
  · intro h q l
    obtain ⟨r,k,a|b⟩ := x.casesAt q
    · exact ⟨r,k,true,a,(h _ (k.trans l)).mp a⟩
    · exact ⟨r,k,false,b,fun s sr m => b _ sr ((h s (sr.trans (k.trans l))).mpr m)⟩

def branchValue (P : Type) [Preorder P] (T : LevelTree ρ) : Value P :=
  close fun p => Nonempty (BranchDecisions T p)

theorem branch_of_ground {T : LevelTree ρ} (h : T.HasBranch) :
    branchValue P T = ⊤ :=
  top_unique fun _ _ q _ => ⟨q,le_rfl,⟨BranchDecisions.of_ground q h⟩⟩

def selectKey (y : Points 1 → Value P) : Value P :=
  ⨅ l, reads (y l) fun b => Eval.test P (mu (FiniteHeight.Tower.tag (l,b)))

def row (Y : Name ρ P) (d : Value P) : Option (Index ρ) → Value P
  | none => d
  | some k => Y k

variable {m : ℕ} {B : Set Mu} {z : B × Kappa → Mu → Mu} {L : Bottom m}
    {e : ∀ j, Numbered (L j)} {D : Plan (Family z e)} {X : Entries D}

def selectRow (L : Bottom m) (b : Output m) (Y : Name (K m) P) (d : Value P) : Value P :=
  ⨅ k, reads (row Y d k) fun v => branchValue P (L (FiniteHeight.Tower.bottom m (b,k,v)))

namespace Result
variable (res : Result D X)
include res

theorem upper_value {ν} (reg : RegularHeight ν) (lt : ℵ₁ < ν) (T : LevelTree ν) :
    branchValue D.Cond T = Value.const D.Cond T.HasBranch := by
  apply Value.ext
  intro p
  constructor
  · intro h
    obtain ⟨_,_,⟨br⟩⟩ := h p le_rfl
    exact res.upper reg lt br
  · exact fun b q _ => ⟨q,le_rfl,⟨BranchDecisions.of_ground q b⟩⟩

theorem key_value {a : Set (Points 1)} (ha : B = Preparation.requested a)
    (l : Points 1) (b : Bool) :
    Eval.test D.Cond (mu (FiniteHeight.Tower.tag (l,b))) =
      lit (Value.const D.Cond (l ∈ a)) b := by
  rw [Eval.exact_value _ B (fun p => res.named p _)]
  have iff : mu (FiniteHeight.Tower.tag (l,b)) ∈ B ↔ FiniteHeight.Tower.digit a l = b := by
    rw [ha,Preparation.requested_iff]
    constructor
    · rintro ⟨k,h⟩
      obtain ⟨rfl,e⟩ := Prod.mk.inj (FiniteHeight.Tower.tag.injective h)
      exact e
    · exact fun e => ⟨l,by rw [e]⟩
  apply Value.ext
  intro p
  cases b
  · rw [← Bool.not_eq_true,FiniteHeight.Tower.digit_iff] at iff
    exact ⟨fun m _ _ => iff.mp m,fun n => iff.mpr (n p le_rfl)⟩
  · exact iff.trans (FiniteHeight.Tower.digit_iff ..)

theorem key_iff {a : Set (Points 1)} (ha : B = Preparation.requested a)
    (y : Points 1 → Value D.Cond) (p : D.Cond) :
    (selectKey y).atCond p ↔ ∀ l, Same p (y l) (Value.const D.Cond (l ∈ a)) := by
  simp only [selectKey,all_at,res.key_value ha,reads_iff]

theorem branch_value (b : Output m) (k) (v : Bool) :
    branchValue D.Cond (L (FiniteHeight.Tower.bottom m (b,k,v))) = lit (bit (full X b) k) v := by
  apply Value.ext
  intro p
  constructor
  · exact fun h => Value.regular _ fun q l => by
      obtain ⟨r,rq,n⟩ := h q l
      exact ⟨r,rq,(res.digits b k v r).mp n⟩
  · exact fun h q l => ⟨q,le_rfl,(res.digits b k v q).mpr (Value.down _ l h)⟩

theorem row_iff (b : Output m) (Y : Name (K m) D.Cond) (d : Value D.Cond) (p : D.Cond) :
    (selectRow L b Y d).atCond p ↔
    (∀ i, Same p (Y i) (full X b i)) ∧ Same p d (StationaryName.tag (full X b)) := by
  simp only [selectRow,all_at,res.branch_value,reads_iff]
  exact ⟨fun h => ⟨fun i => h (some i),h none⟩,fun h k => by
    cases k with
    | none => exact h.2
    | some i => exact h.1 i⟩

theorem all_subsets (Y : Name (K m) D.Cond) :
    ∃ b, selectRow L b Y (StationaryName.tag Y) = ⊤ := by
  obtain ⟨b,eq⟩ := res.writes.onto Y
  refine ⟨b,top_unique fun p _ => (res.row_iff ..).mpr ?_⟩
  rw [eq]
  exact ⟨fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end Result
theorem stationarity_mono {Y Z : Name ρ P} (h : ∀ i, Same p (Y i) (Z i))
    (stat : StationaryAt Y p) : StationaryAt Z p := by
  intro q l c hc
  apply (some_at ..).mpr
  intro r k
  obtain ⟨s,a,i,m,n⟩ := (some_at ..).mp (stat q l c hc) r k
  exact ⟨s,a,i,(h i s (a.trans (k.trans l))).mp m,n⟩

theorem Result.correct_bit (res : Result D X) (b : Output m)
    (Y : Name (K m) D.Cond) (d : Value D.Cond) {p : D.Cond}
    (read : (selectRow L b Y d).atCond p) :
    ∀ q ≤ p, d.atCond q ↔ StationaryAt Y q := by
  intro q l
  obtain ⟨same,tag⟩ := (res.row_iff ..).mp read
  have eq : d.atCond q ↔ (D.sideValue (slot b none)).atCond q := by
    rw [res.writes.side]
    exact tag q l
  refine (eq.trans (res.positive b q)).trans ⟨?_,?_⟩
  · exact stationarity_mono (fun i r h => (same i r (h.trans l)).symm)
  · exact stationarity_mono (fun i r h => same i r (h.trans l))

theorem Result.single (res : Result D X) (b : Output m) {Y Z : Name (K m) D.Cond}
    {v w : Value D.Cond} {p : D.Cond} (a : (selectRow L b Y v).atCond p)
    (c : (selectRow L b Z w).atCond p) :
    (∀ i, Same p (Y i) (Z i)) ∧ Same p v w := by
  obtain ⟨f,h⟩ := (res.row_iff ..).mp a
  obtain ⟨g,k⟩ := (res.row_iff ..).mp c
  exact ⟨fun i q l => (f i q l).trans (g i q l).symm,
    fun q l => (h q l).trans (k q l).symm⟩

end Continuum.Iteration.Final
end
