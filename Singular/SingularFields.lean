import SingularRead
noncomputable section
namespace Singular.Read
open Continuum Cardinal Ordinal SingularProduct Godel
abbrev N (n : ℕ) := Continuum.Index (ht n)
def point (j : Fields) := digit (address j)
def cell {n : ℕ} (i : Places n) (k y : N n) := point (.inr ⟨n,i,k,y⟩)
def flag (x : Bits) := point (.inl x)
theorem inTop (j : Fields) : point j ∈ top.val :=
  toZFSet_mem_toZFSet_iff.mpr (Continuum.Index.rank_lt _)
theorem injective : Function.Injective point := by
  intro x y h
  apply address.injective
  apply Continuum.Index.rank_inj
  simpa only [point,digit,rank_toZFSet] using congrArg ZFSet.rank h

def Allowed (x : Z) := ∃ j, point j = x
def Need (x : Z) := ∃ n, ∃ i : Places n, ∃ k y, cell i k y = x
def Answers (x z : Z) :=
  ∃ n, ∃ i : Places n, ∃ k y u, cell i k y = x ∧ cell i k u = z
def Fits {n : ℕ} (L : LevelTree (ht n)) (k y l u : N n) :=
  y ∈ L.level k ∧ (k = l → y = u) ∧ (k < l → L.pred y u)
def Reject (T : Trees) (b : Bool) (x z w : Z) :=
  ∃ n, ∃ i : Places n, ∃ k y l u, flag i.val = x ∧ cell i k y = z ∧ cell i l u = w ∧
    ¬Fits (T n (i,b)) k y l u

/-- Four local relations alone are consulted at the empty-predicate site. -/
structure Catalogue (Q : Queries) (T : Trees) : Prop where
  good : ∀ x ∈ top.val, run Q.good (site K) x x x ↔ Allowed x
  need : ∀ x ∈ top.val, run Q.need (site K) x x x ↔ Need x
  answer : ∀ x ∈ top.val, ∀ y ∈ top.val, run Q.answer (site K) x y y ↔ Answers x y
  reject : ∀ b, ∀ x ∈ top.val, ∀ y ∈ top.val, ∀ z ∈ top.val,
    run (Q.reject b) (site K) x y z ↔ Reject T b x y z

variable {Q : Queries} {T : Trees} {A : Z} {n : ℕ}

def readBit (A : Z) (x : Bits) : Bool := by
  classical
  exact decide (flag x ∈ A)
theorem readBit_eq (A : Z) (x : Bits) : readBit A x = true ↔ flag x ∈ A := by
  simp [readBit]

def Checked (T : Trees) (A : Z) :=
  (A ⊆ top.val ∧ ∀ x ∈ A, Allowed x) ∧
  (∀ n, ∀ i : Places n, ∀ k, ∃ y, cell i k y ∈ A) ∧
  ∀ n, ∀ i : Places n, ∀ k y l u, cell i k y ∈ A → cell i l u ∈ A →
    Fits (T n (i,readBit A i.val)) k y l u

theorem reply {i : Places n} {k y : N n} {z : Z} (h : Answers (cell i k y) z) :
    ∃ u, cell i k u = z := by
  obtain ⟨m,j,l,v,u,e,f⟩ := h
  have eq := injective e
  cases eq
  exact ⟨u,f⟩

theorem checking (c : Catalogue Q T) : Valid Q top.val (site K) A ↔ Checked T A := by
  constructor
  · rintro ⟨⟨sub,good⟩,need,ok⟩
    refine ⟨⟨sub,fun x m => (c.good x (sub m)).mp (good x m)⟩,?_,?_⟩
    · intro n i k
      have g : cell i k k ∈ top.val := inTop _
      obtain ⟨x,h,d⟩ := need _ g ((c.need _ g).mpr ⟨n,i,k,k,rfl⟩)
      obtain ⟨y,rfl⟩ := reply ((c.answer _ g _ (sub h)).mp d)
      exact ⟨_,h⟩
    · intro n i k y l u e f
      have g : flag i.val ∈ top.val := inTop _
      have both := ok _ g _ e _ f
      by_contra bad
      have reject := (c.reject _ _ g _ (sub e) _ (sub f)).mpr
        (show Reject T (readBit A i.val) _ _ _ from ⟨n,i,k,y,l,u,rfl,rfl,rfl,bad⟩)
      by_cases pos : flag i.val ∈ A
      · rw [(readBit_eq _ _).mpr pos] at reject
        exact both.1 pos reject
      have neg := Bool.eq_false_iff.mpr (mt (readBit_eq _ _).mp pos)
      rw [neg] at reject
      exact both.2 pos reject
  · rintro ⟨⟨sub,good⟩,hit,ok⟩
    refine ⟨⟨sub,fun x m => (c.good x (sub m)).mpr (good x m)⟩,?_,?_⟩
    · intro x hx d
      obtain ⟨n,i,k,y,rfl⟩ := (c.need _ hx).mp d
      obtain ⟨u,f⟩ := hit n i k
      exact ⟨_,f,(c.answer _ hx _ (sub f)).mpr ⟨n,i,k,y,u,rfl,rfl⟩⟩
    · intro x hx y e z f
      have no (b : Bool) (h : ∀ i, flag i = x → readBit A i = b)
          (r : run (Q.reject b) (site K) x y z) : False := by
        obtain ⟨n,i,k,v,l,u,t,rfl,rfl,bad⟩ := (c.reject _ _ hx _ (sub e) _ (sub f)).mp r
        exact bad (h i.val t ▸ ok n i k v l u e f)
      exact ⟨fun m => no true (fun _ t => (readBit_eq _ _).mpr (t.symm ▸ m)),
        fun m => no false (fun _ t => Bool.eq_false_iff.mpr
          (mt (readBit_eq _ _).mp (t.symm ▸ m)))⟩

theorem coded (d : Bits → Bool) (b : Paths) (j : Fields) :
    point j ∈ (code address d b).val ↔ field d b j :=
  exactField _ _ _ _

theorem codeBit (d : Bits → Bool) (b : Paths) :
    readBit (code address d b).val = d := by
  funext x
  exact Bool.eq_iff_iff.mpr ((readBit_eq _ x).trans (coded _ _ (.inl x)))

theorem record_iff (a : V) :
    Checked T a.val ↔ ∃ d b, Matches T d b ∧ a = code address d b := by
  constructor
  · rintro ⟨⟨sub,good⟩,hit,ok⟩
    choose b hb using hit
    refine ⟨readBit a.val,b,?_,?_⟩
    · intro n i
      exact ⟨fun k => (ok n i _ _ _ _ (hb n i k) (hb n i k)).1,
        fun {k l} h => (ok n i _ _ _ _ (hb n i k) (hb n i l)).2.2 h⟩
    · have same (j : Fields) : point j ∈ a.val ↔ field (readBit a.val) b j := by
        rcases j with x | ⟨n,i,k,y⟩
        · exact (readBit_eq _ _).symm
        change cell i k y ∈ a.val ↔ b n i k = y
        exact ⟨fun h => (ok n i _ _ _ _ (hb n i k) h).2.1 rfl,
          fun h => h ▸ hb n i k⟩
      apply Subtype.ext
      apply ZFSet.ext
      intro x
      constructor
      · intro m
        obtain ⟨j,rfl⟩ := good x m
        exact (coded _ _ _).mpr ((same j).mp m)
      · intro m
        simp only [SingularProduct.code,ZFSet.mem_sep] at m
        obtain ⟨_,j,h,rfl⟩ := m
        exact (same j).mpr h
  · rintro ⟨d,b,h,rfl⟩
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro x m
      simp only [SingularProduct.code,ZFSet.mem_sep] at m
      exact m.1
    · intro x m
      simp only [SingularProduct.code,ZFSet.mem_sep] at m
      obtain ⟨_,j,_,rfl⟩ := m
      exact ⟨j,rfl⟩
    · exact fun n i k => ⟨b n i k,(coded d b (.inr ⟨n,i,k,b n i k⟩)).mpr rfl⟩
    · intro n i k y l u p q
      have t : b n i k = y := (coded d b (.inr ⟨n,i,k,y⟩)).mp p
      have v : b n i l = u := (coded d b (.inr ⟨n,i,l,u⟩)).mp q
      rw [codeBit,← t,← v]
      exact ⟨(h n i).1 _,congrArg _,fun lt => (h n i).2 lt⟩

theorem decode (c : Catalogue Q T) (a : V) :
    Code.Works (test Q) a ↔ ∃ d b, Matches T d b ∧ a = code address d b :=
  (works _ _).trans ((checking c).trans (record_iff _))

theorem realized (c : Catalogue Q T) {e : Bits × ℕ ↪ Bits} {d : Bits → Bool}
    (sep : Distinguishes e d) (pattern : Pattern T d)
    (cover : ∀ b, Matches T d b → ∀ x : V, ClassOf (code address d b).val x.val) :
    (formula Q).holds (Continuum.Language.Rel (Height.At (ℵ_ (ω+1)))) ∧
    (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = ℵ_ (ω+1)) := by
  obtain ⟨b,hb,only⟩ := uniqueRecord pattern
  have eq (z) (h : Code.Works (test Q) z) : z = code address d b := by
    obtain ⟨a,w,m,rfl⟩ := (decode c _).mp h
    obtain ⟨rfl,rfl⟩ := only _ _ m
    rfl
  have sat := (actual (test Q)).mpr
    ⟨fresh sep,fun _ _ u v => (eq _ u).trans (eq _ v).symm,
      fun x => ⟨_,(decode c _).mpr ⟨d,b,hb,rfl⟩,cover b hb x⟩⟩
  exact ⟨sat,Godel.plateau _ sat⟩
end Singular.Read
end
