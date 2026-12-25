module

public import Continuum.Addresses
public import Continuum.LevelTree
public import Continuum.Assembly

/-!
# The typed two-table, two-tree decoder

The definition of D uses only positive branch witnesses. The absence of
branches on the other side enters the proof of exactness, outside D.
-/

@[expose] public section
namespace Continuum.Decoder
open Cardinal Packing

abbrev First := Table ℵ₁
abbrev Second := Table (ℵ_ 2)
abbrev Upper := LevelTree (ℵ_ 2)
abbrev Lower := LevelTree ℵ₁

def Encodes (a : Set Mu) (P : First) : Prop :=
  ∀ u v s, P u v = some s ↔ base (u,v,s) ∈ a

def ReadsTable (P : First) (Q : Second) : Prop :=
  ∀ u v s, P.Read (cell (u,v,s)) (decide (Q u v = some s))

def ReadsTree (Q : Second) (j : Lambda) (U : Upper) : Prop :=
  ∀ k u v, Q.Read (predicate (j,k,u,v)) (U.bit k u v)

def Certified (Q : Second) (j : Lambda) : Prop :=
  ∃ U, ReadsTree Q j U ∧ U.HasBranch

def Recovers (Q : Second) (b : Lambda) (n : ℕ) (s : Bool) (T : Lower) : Prop :=
  ∀ k u v, Certified Q (request (b,n,s,k,u,v,T.bit k u v))

open scoped Classical in
noncomputable def digit (x : RealCode) (n : ℕ) : Bool := decide (n ∈ x)

def D (a : Set Mu) (b : Lambda) (x : RealCode) : Prop :=
  ∃ P Q, Encodes a P ∧ ReadsTable P Q ∧
    ∀ n s, ∃ T, Recovers Q b n s T ∧ (s = digit x n → T.HasBranch)

theorem option_ext {a b : Option Bool} (e : ∀ s, a = some s ↔ b = some s) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some s => exact (e s).mpr rfl
  | some s => exact ((e s).mp rfl).symm

theorem Encodes.unique {a : Set Mu} {P P' : First}
    (h : Encodes a P) (h' : Encodes a P') : P = P' := by
  funext u v
  exact option_ext fun s => (h u v s).trans (h' u v s).symm

theorem ReadsTable.unique {P : First} {Q Q' : Second}
    (h : ReadsTable P Q) (h' : ReadsTable P Q') : Q = Q' := by
  funext u v
  apply option_ext
  intro s
  have e := (h u v s).unique regular_mu (h' u v s)
  exact (decide_eq_true_iff.symm.trans (by rw [e,decide_eq_true_iff]))

theorem ReadsTree.unique {Q : Second} {j : Lambda} {U U' : Upper}
    (h : ReadsTree Q j U) (h' : ReadsTree Q j U') : U = U' :=
  LevelTree.ext fun k u v => (h k u v).unique regular_kappa (h' k u v)

theorem ReadsTree.certified {Q : Second} {j : Lambda} {U : Upper}
    (h : ReadsTree Q j U) : Certified Q j ↔ U.HasBranch := by
  constructor
  · rintro ⟨T,hT,b⟩
    exact hT.unique h ▸ b
  · exact fun b => ⟨U,h,b⟩

abbrev Family := Lambda → ℕ → Bool → Lower
abbrev Forest := Lambda → Upper

/-- The prescribed set of indices for the upper product. -/
def selected (T : Family) : Set Lambda :=
  {j | ∃ b n s k u v, request (b,n,s,k,u,v,(T b n s).bit k u v) = j}

theorem selected_iff (T : Family) (b : Lambda) (n : ℕ) (s : Bool) (k : Fin 3)
    (u v : Mu) (d : Bool) :
    request (b,n,s,k,u,v,d) ∈ selected T ↔ d = (T b n s).bit k u v := by
  constructor
  · rintro ⟨b',n',s',k',u',v',e⟩
    have eq := request.injective e
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
    rfl
  · rintro rfl
    exact ⟨b,n,s,k,u,v,rfl⟩

theorem recovers_iff {Q : Second} {U : Forest} {T : Family}
    (upper : ∀ j, ReadsTree Q j (U j))
    (branches : ∀ j, (U j).HasBranch ↔ j ∈ selected T)
    (b : Lambda) (n : ℕ) (s : Bool) (S : Lower) :
    Recovers Q b n s S ↔ S = T b n s := by
  unfold Recovers
  simp only [fun j => (upper j).certified,branches,selected_iff]
  exact ⟨fun f => LevelTree.ext f,fun h => by rw [h]; intros; rfl⟩

/-- This is information required in the final universe. Neither the pattern of
branches nor the intended enumeration forms part of the definition of D. -/
structure Setup (a : Set Mu) (r : Lambda → RealCode) where
  P : First
  Q : Second
  U : Forest
  T : Family
  key : Encodes a P
  tables : ReadsTable P Q
  upper : ∀ j, ReadsTree Q j (U j)
  chosen : ∀ j, (U j).HasBranch ↔ j ∈ selected T
  sides : ∀ b n s, (T b n s).HasBranch ↔ s = digit (r b) n

theorem Setup.exact {a : Set Mu} {r : Lambda → RealCode} (W : Setup a r)
    (b : Lambda) (x : RealCode) : D a b x ↔ x = r b := by
  constructor
  · rintro ⟨P,Q,hP,hQ,g⟩
    have e := hP.unique W.key
    subst P
    have e := hQ.unique W.tables
    subst Q
    apply Set.ext
    intro n
    obtain ⟨T,hT,br⟩ := g n (digit x n)
    have e := (recovers_iff W.upper W.chosen b n _ T).mp hT
    subst T
    have he := (W.sides b n _).mp (br rfl)
    have iff (y : RealCode) : digit y n = true ↔ n ∈ y := by simp [digit]
    rw [← iff,← iff (r b),he]
  · rintro rfl
    refine ⟨W.P,W.Q,W.key,W.tables,fun n s => ⟨W.T b n s,?_,(W.sides b n s).mpr⟩⟩
    exact (recovers_iff W.upper W.chosen b n s _).mpr rfl

/-- The semantic end of the argument with all address recipes and D fixed. -/
theorem Setup.holds {a : Set Mu} {r : Lambda → RealCode} (W : Setup a r)
    (t : Language.Assembly.Tests) (checks : Language.Assembly.Correct t tag D)
    (bits : {i | Test.E i} = Paired.target tag a)
    (size : (ℵ_ 3 : Cardinal.{0}) ≤ 𝔠) (onto : Function.Surjective r) :
    (Language.Assembly.sentence t).holds Hereditary.mem :=
  Language.Assembly.Correct.holds t tag D checks a bits size r onto W.exact

end Continuum.Decoder
