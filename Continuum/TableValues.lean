module

public import Continuum.OutputValues

/-! # Club readings of arbitrary table names in the final extension

The enumeration at each address can be fixed before forcing. On a cone
where a table agrees with the prepared one, a new club can only witness
the prepared bit. This applies independently at each address.
-/

@[expose] public section
noncomputable section
namespace Continuum
open Cardinal Set Value StationaryName Iteration.Final BooleanTest

theorem Table.read_fixed {ρ : Cardinal.{0}} (reg : RegularHeight ρ) (W : Table ρ)
    (b : Address ρ) (v : Bool) (e : Enum b) :
    W.Read b v ↔ ∃ C : Set (Index ρ), IsClub C ∧ ∀ i ∈ C, W i (column e i) = some v := by
  constructor
  · rintro ⟨f,D,h,d⟩
    obtain ⟨A,a,u⟩ := agree reg e f
    refine ⟨D ∩ A,h.inter reg.cof_ne a,fun i m => ?_⟩
    have eq : column e i = column f i := by
      apply Index.rank_inj
      rw [column_rank,column_rank,u i m.2]
    rw [eq]
    exact d i m.1
  · rintro ⟨C,h,d⟩
    exact ⟨e,C,h,d⟩

end Continuum

namespace Continuum.FiniteHeight.Tower.Eval
open Cardinal Set Value StationaryName Iteration.Final BooleanTest

variable {P : Type} [Preorder P] {p q : P} {i n : ℕ}

theorem restrict {x y : Value P} (h : Same p x y) (l : q ≤ p) : Same q x y :=
  fun _ d => h _ (d.trans l)

theorem local_reads (x y : Value P) (z : Bool → Value P)
    (h : ∀ b, Same p (z b) (lit y b)) :
    (reads x z).atCond p ↔ Same p x y := by
  rw [← reads_iff,reads,reads,some_at,some_at]
  constructor
  · intro m q l
    obtain ⟨r,k,b,u,v⟩ := m q l
    exact ⟨r,k,b,u,(h b r (k.trans l)).mp v⟩
  · intro m q l
    obtain ⟨r,k,b,u,v⟩ := m q l
    exact ⟨r,k,b,u,(h b r (k.trans l)).mpr v⟩

theorem const_lit (P : Type) [Preorder P] (a : Prop) (b : Bool) [Decidable a] :
    lit (Value.const P a) b = Value.const P (decide a = b) := by
  apply Value.ext
  intro p
  cases b
  · rw [← Bool.not_eq_true,decide_eq_true_iff]
    exact ⟨fun h => h p le_rfl,fun h _ _ => h⟩
  · rw [decide_eq_true_iff]; rfl

abbrev Cells (i : ℕ) (P : Type) [Preorder P] :=
  Points i → Points i → Bool → Value P

def checkTab (W : Tab i) : Cells i P := fun u v b => Value.const _ (W u v = some b)

def Matches (p : P) (Z : Cells i P) (W : Tab i) :=
  ∀ u v b, Same p (Z u v b) (checkTab W u v b)

theorem Matches.down {Z : Cells i P} {W : Tab i} (h : Matches p Z W) (l : q ≤ p) :
    Matches q Z W := fun u v b => restrict (h u v b) l

theorem checked (p : P) (W : Tab i) : Matches p (checkTab W) W :=
  fun _ _ _ _ _ => Iff.rfl

def hit (Z : Cells i P) (a : Table.Address (base i)) (v : Bool) : Value P :=
  close fun p => ∃ c : Name (base i) P, ClubAt c p ∧
    ∀ q ≤ p, ∀ j, (c j).atCond q → (Z j (Table.column (Table.enumeration a) j) v).atCond q

def MeetsGround (P : Type) [Preorder P] :=
  ∀ {ρ : Cardinal.{0}}, RegularHeight ρ → ∀ {c : Name ρ P} {p : P}, ClubAt c p →
    ∀ C : Set (Continuum.Index ρ), IsClub C → ∃ q ≤ p, ∃ j ∈ C, (c j).atCond q

theorem meets_ccc (club : Jech113a) (ccc : CCC P) : MeetsGround P := by
  intro ρ reg c p h C g
  obtain ⟨s,u,D,hD,sub⟩ := club _ reg P (chain reg ccc) c p h
  let _ := Continuum.Index.nonempty reg.unct.le
  obtain ⟨i,hi,_⟩ := (g.inter reg.cof_ne hD).isCofinal (Classical.arbitrary _)
  exact ⟨s,u,i,hi.1,sub i hi.2⟩

theorem hit_iff (meet : MeetsGround P) (reg : RegularHeight (base i))
    {Z : Cells i P} {W : Tab i} (m : Matches p Z W) (a : Table.Address (base i))
    {v : Bool} (w : W.Read a v) (b : Bool) :
    Same p (hit Z a b) (Value.const _ (v = b)) := by
  intro q l
  constructor
  · intro z
    obtain ⟨r,k,c,h,d⟩ := z q le_rfl
    obtain ⟨C,hC,f⟩ := (Table.read_fixed reg W a v (Table.enumeration a)).mp w
    obtain ⟨s,u,j,hj,hit⟩ := meet reg h C hC
    have eq := (m _ _ _ _ (u.trans (k.trans l))).mp (d s u j hit)
    exact Option.some.inj ((f j hj).symm.trans eq)
  · intro h
    change v = b at h
    subst b
    obtain ⟨C,hC,d⟩ := (Table.read_fixed reg W a v (Table.enumeration a)).mp w
    intro r k
    exact ⟨r,le_rfl,_,ground hC r,fun s u j hj =>
      (m _ _ _ _ (u.trans (k.trans l))).mpr (d j hj)⟩


def Functional (Z : Cells i P) (p : P) :=
  ∀ q ≤ p, ∀ u v b d, (Z u v b).atCond q → (Z u v d).atCond q → b = d

theorem Matches.functional {Z : Cells i P} {W : Tab i} (m : Matches p Z W) :
    Functional Z p := by
  intro q l u v b d x y
  have e : W u v = some b := (m _ _ _ q l).mp x
  exact Option.some.inj (e.symm.trans ((m _ _ _ q l).mp y))

def step (Z : Cells i P) (Y : Cells (i+1) P) (p : P) :=
  ∀ u v s, (reads (Y u v s) (hit Z (cell i (u,v,s)))).atCond p

theorem step_iff (meet : MeetsGround P) {Z : Cells (n+1) P}
    {W : Tab (n+1)} {U : Tab (n+1+1)} (m : Matches p Z W) (w : Step W U)
    (Y : Cells (n+1+1) P) : step Z Y p ↔ Matches p Y U := by
  unfold step Matches
  refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun s => ?_
  apply local_reads
  intro b
  unfold checkTab
  rw [const_lit]
  exact hit_iff meet (regular _) m _ (w u v s) b

def supply (y : Points 1 → Value P) : (n : ℕ) → Cells (n+1) P → P → Prop
  | 0, Z, p => Functional Z p ∧ ∀ u v s, Same p (Z u v s) (y (triple 1 (u,v,s)))
  | n+1, Z, p => Functional Z p ∧ ∃ Y, supply y n Y p ∧ step Y Z p

theorem supply_iff (meet : MeetsGround P) {a : Set (Points 1)}
    {y : Points 1 → Value P} (key : ∀ l, Same p (y l) (Value.const _ (l ∈ a)))
    {W : Tab (n+1)} (s : Supply a n W) (Z : Cells (n+1) P) :
    supply y n Z p ↔ Matches p Z W := by
  induction n with
  | zero =>
    rw [Supply] at s
    rw [supply]
    have eq (u v b) : Same p (y (triple 1 (u,v,b))) (checkTab W u v b) :=
      fun q l => (key _ q l).trans (s u v b).symm
    constructor
    · exact fun h u v b q l => (h.2 u v b q l).trans (eq u v b q l)
    · exact fun h => ⟨h.functional,fun u v b q l => (h u v b q l).trans (eq u v b q l).symm⟩
  | succ n ih =>
    rw [Supply] at s
    obtain ⟨V,r,w⟩ := s
    rw [supply]
    constructor
    · rintro ⟨_,Y,g,t⟩
      exact (step_iff meet ((ih r Y).mp g) w Z).mp t
    · intro h
      exact ⟨h.functional,checkTab V,(ih r _).mpr (checked _ _),
        (step_iff meet (checked p V) w Z).mpr h⟩


end Continuum.FiniteHeight.Tower.Eval
end
