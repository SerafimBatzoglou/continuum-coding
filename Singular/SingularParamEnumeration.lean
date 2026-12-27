import SingularParamGraph
noncomputable section
namespace Singular.Wide.Ordering
open Continuum Language Godel Ranks Syntax Cardinal Ordinal
open Param (Space Record)
variable {κ : Cardinal.{0}} {A : Z}

open scoped Classical
open Orders (Project synProj)
abbrev Sub (κ : Cardinal.{0}) := {x : Space κ // x.val ⊆ κ.ord.toZFSet}
def D (κ : Cardinal.{0}) : Bool → Type 1
  | false => Space κ
  | true => Sub κ

def encode : (b : Bool) → D κ b → Space κ
  | false => id
  | true => Subtype.val

def name (b : Bool) (x : D κ b) := (encode b x).val
theorem inj (b : Bool) : Function.Injective (encode (κ := κ) b) := by
  cases b
  · exact Function.injective_id
  · exact Subtype.val_injective
theorem name_inj (b : Bool) : Function.Injective (name (κ := κ) b) :=
  Subtype.val_injective.comp (inj b)

def Output (b : Bool) (k i z W : Z) :=
  ∃ w ∈ W, ∃ r ∈ W, Raw k i r w ∧ Project b k r z

variable {W : Type 1} {α : Type} {v : Env W α} {a c d e : W → Z}
theorem synOut (b : Bool) (k : Term v a) (i : Term v c) (z : Term v d) (u : Term v e) :
    Built v (fun w => Output b (a w) (c w) (d w) (e w)) := by
  unfold Output
  repeat' first | apply synRaw | apply synProj | matrixStep


def empty (inf : ℵ₀ ≤ κ) : Sub κ := ⟨⟨∅,smallEmpty inf⟩,ZFSet.empty_subset _⟩
def project (inf : ℵ₀ ≤ κ) : (b : Bool) → Space κ → D κ b
  | false, r => r
  | true, r => if h : r.val ⊆ κ.ord.toZFSet then ⟨r,h⟩ else empty inf

theorem proj (inf : ℵ₀ ≤ κ) (b : Bool) (r : Space κ) (z : Z) :
    Project b κ.ord.toZFSet r.val z ↔ name b (project inf b r) = z := by
  cases b
  · rfl
  · by_cases h : r.val ⊆ κ.ord.toZFSet
    · simp [Project,h,project,name,encode]
    · simp [Project,h,project,name,encode,empty,Num,eq_comm]
theorem retract (inf : ℵ₀ ≤ κ) (b : Bool) (x : D κ b) :
    project inf b (encode b x) = x := by
  cases b
  · rfl
  · change Sub κ at x
    simp [project,encode,x.property]
    rfl

open Recipe (value value_eq rankWF edge child childRank)
theorem valueSmall (inf : ℵ₀ ≤ κ) (a r : Z) (h : Tickets.Small κ r) :
    Tickets.Small κ (value a r) := by
  induction r using rankWF.induction with
  | h r ih =>
    rw [value_eq]
    have c := ((Height.at_succ inf _).mp h).self
    apply Tickets.smallRange inf _ ((mk_le_of_injective Subtype.val_injective).trans c)
    intro i
    obtain ⟨b,m,_⟩ := edge i
    exact ih _ (childRank m) (Height.down (Height.down (Height.down h m)
      (show ({child i} : Z) ∈ pr (child i) b by simp [pr,ZFSet.pair])) (by simp))

def valAt (h : Canonical κ A) (j : Pos κ) : Space κ :=
  ⟨raw h j,valueSmall h.inf _ _ ((site_eq (h.inf.trans_lt (Order.lt_succ _))).mp
    (listing_mem (h.inf.trans (Order.le_succ _)) j)).2⟩
def atPos (h : Canonical κ A) (b : Bool) (j : Pos κ) : D κ b :=
  project h.inf b (valAt h j)
theorem out_iff (h : Canonical κ A) (b : Bool) (i z : Z) :
    (∃ W, Output b κ.ord.toZFSet i z W) ↔ ∃ j : Pos κ, pt j = i ∧ name b (atPos h b j) = z := by
  constructor
  · rintro ⟨W,w,_,r,_,m,q⟩
    obtain ⟨j,rfl,rfl⟩ := (raw_iff h i r).mp ⟨w,m⟩
    exact ⟨j,rfl,(proj h.inf b (valAt h j) z).mp q⟩
  · rintro ⟨j,rfl,rfl⟩
    obtain ⟨w,m⟩ := (raw_iff h (pt j) (raw h j)).mpr ⟨j,rfl,rfl⟩
    exact ⟨{w,raw h j},w,by simp,_,by simp,m,(proj h.inf b (valAt h j) _).mpr rfl⟩


theorem at_onto (h : Canonical κ A) (b : Bool) : Function.Surjective (atPos h b) := by
  intro x
  obtain ⟨j,q⟩ := Param.lists h.inf h.toRecord (encode b x).property
  have e : valAt h j = encode b x := Subtype.ext q
  exact ⟨j,by rw [atPos,e,retract]⟩

theorem size (inf : ℵ₀ ≤ κ) (b : Bool) : Nonempty (Pos κ ↪ D κ b) := by
  have l : #(Pos κ) ≤ #(Height.Idx κ.ord.toZFSet.powerset) := by
    change #(Order.succ κ).ord.ToType ≤ κ.ord.toZFSet.powerset.card
    rw [mk_ord_toType,ZFSet.card_powerset,topCard]
    exact Order.succ_le_iff.mpr (cantor κ)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp l
  let e : Height.Idx κ.ord.toZFSet.powerset → Sub κ := fun i =>
    let x := Height.enum _ i
    let d := ZFSet.mem_powerset.mp x.property
    ⟨⟨_,Param.subset inf d (Param.point inf).property⟩,d⟩
  have inj : Function.Injective e := by
    intro i j h
    exact (Height.enum _).injective (Subtype.ext (congrArg (fun x : Sub κ => x.val.val) h))
  let g := f.trans ⟨e,inj⟩
  cases b
  · exact ⟨g.trans ⟨Subtype.val,Subtype.val_injective⟩⟩
  · exact ⟨g⟩

end Singular.Wide.Ordering
end
