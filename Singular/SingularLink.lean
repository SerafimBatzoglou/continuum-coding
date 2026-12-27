import SingularCohen
namespace SingularProduct
open Continuum Language Cardinal Ordinal Singular
open Singular.Code
noncomputable section
/-! Concrete exact field coding in an ordinary universe. The address map
    can be any injection, including the canonical tuple ranks. -/
abbrev Fields := Bits ⊕ Σ n, Places n × Continuum.Index (ht n) × Continuum.Index (ht n)

theorem placeSmall (n : ℕ) : #(Places n) ≤ K :=
  (mk_le_of_injective (Subtype.val_injective (p := fun x => rowOf x = n))).trans_eq
    (mk_ord_toType K)

theorem addressExists : Nonempty (Fields ↪ Bits) := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  have sz (n : ℕ) : #(Continuum.Index (ht n)) ≤ K :=
    (mk_ord_toType _).le.trans (aleph_le_aleph.mpr (natCast_lt_omega0 _).le)
  have cap (n) : #(Places n × Continuum.Index (ht n) × Continuum.Index (ht n)) ≤ K := by
    simp only [mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' (placeSmall n) ((mul_le_mul' (sz n) (sz n)).trans_eq
      (mul_eq_self inf))).trans_eq (mul_eq_self inf)
  apply (le_def _ _).mp
  simp only [Fields,mk_sum,mk_sigma,Cardinal.lift_id,show #Bits = K from mk_ord_toType _]
  apply (add_le_add le_rfl _).trans (Cardinal.add_eq_self inf).le
  apply (sum_le_sum _ (fun _ => K) cap).trans
  rw [sum_const,Cardinal.lift_id,Cardinal.lift_id,mk_nat]
  exact (mul_le_mul' inf le_rfl).trans_eq (mul_eq_self inf)

abbrev Paths := ∀ n, Places n → Continuum.Index (ht n) → Continuum.Index (ht n)
def Matches (T : Trees) (c : Bits → Bool) (b : Paths) :=
  ∀ n (i : Places n), (T n (i,c i.val)).Branch (b n i)
def field (c : Bits → Bool) (b : Paths) : Fields → Prop
  | .inl x => c x = true
  | .inr ⟨n,i,k,y⟩ => b n i k = y

def digit (x : Bits) := (Continuum.Index.rank x).toZFSet
def code (a : Fields ↪ Bits) (c : Bits → Bool) (b : Paths) : V := by
  let z := top.val.sep fun x => ∃ j, field c b j ∧ digit (a j) = x
  exact ⟨z,sub ZFSet.sep_subset top.property⟩

theorem exactField (a : Fields ↪ Bits) (c : Bits → Bool) (b : Paths) (j : Fields) :
    digit (a j) ∈ (code a c b).val ↔ field c b j := by
  have inj : Function.Injective digit := by
    intro x y h
    apply Continuum.Index.rank_inj
    have eq := congrArg ZFSet.rank h
    simpa only [digit,rank_toZFSet] using eq
  rw [code]
  simp only [ZFSet.mem_sep]
  constructor
  · rintro ⟨_,i,h,e⟩
    exact a.injective (inj e) ▸ h
  · exact fun h => ⟨toZFSet_mem_toZFSet_iff.mpr (Continuum.Index.rank_lt _),j,h,rfl⟩

def Pattern (T : Trees) (c : Bits → Bool) :=
  ∀ n (i : Places n) (v : Bool),
    ((T n (i,v)).HasBranch ↔ c i.val = v) ∧
    ∀ x y, (T n (i,v)).Branch x → (T n (i,v)).Branch y → x = y

theorem uniqueRecord {T : Trees} {c : Bits → Bool} (p : Pattern T c) :
    ∃ b, Matches T c b ∧ ∀ d w, Matches T d w → d = c ∧ w = b := by
  choose f hf using fun n i => (p n i (c i.val)).1.mpr rfl
  refine ⟨f,hf,?_⟩
  intro d w h
  have eq : d = c := by
    funext x
    let i : Places (rowOf x) := ⟨x,rfl⟩
    exact ((p _ i (d x)).1.mp ⟨w _ i,h _ i⟩).symm
  subst d
  exact ⟨rfl,funext fun n => funext fun i => (p _ i (c i.val)).2 _ _ (h n i) (hf n i)⟩

/-- Exact remaining interface at the change of universe. The hypotheses
    concern the concrete bounded tests, generic branch pattern and the
    hierarchy. No forcing assertion is implicit in this result. -/
theorem application (D R : Matrix Slot) (a : Fields ↪ Bits) (T : Trees)
    (e : Bits × ℕ ↪ Bits) (c : Bits → Bool) (diff : Distinguishes e c)
    (pattern : Pattern T c)
    (test : ∀ z, Works D z ↔ ∃ d b, Matches T d b ∧ z = code a d b)
    (ranked : ∀ z i x y, AtRank R z i x → AtRank R z i y → x = y)
    (levels : ∀ b, Matches T c b → ∀ x, ∃ j, AtRank R (code a c b) j x) :
    (sentence (decoder D R)).holds (Rel (Height.At (ℵ_ (ω+1)))) ∧
    (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ ℵ_ ω → 2 ^ ν = ℵ_ (ω+1)) := by
  obtain ⟨b,hb,only⟩ := uniqueRecord pattern
  have eq (z) (h : Works D z) : z = code a c b := by
    obtain ⟨d,w,m,rfl⟩ := (test _).mp h
    obtain ⟨rfl,rfl⟩ := only _ _ m
    rfl
  have sat := (meaning D R ranked).mpr
    ⟨fresh diff,fun _ _ u v => (eq _ u).trans (eq _ v).symm,
      fun x => ⟨_,(test _).mpr ⟨c,b,hb,rfl⟩,Or.inr (levels b hb x)⟩⟩
  exact ⟨sat,plateau _ sat⟩
end
end SingularProduct
