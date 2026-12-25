module

public import Continuum.StationaryName

/-! # Finite lists and nice names at an arbitrary regular block height -/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Cardinal Set Value BooleanTest

variable {P I : Type} [Preorder P] {T : Trees P I} {ρ τ : Cardinal.{0}}

/-- Outside the support no value of either total function is recorded. -/
abbrev Code (P I : Type) := P × Cohen I (Bool × Point)

open Classical in
def Raw.code (a : Raw T) : Code P I :=
  (a.base,⟨fun i => if i ∈ a.supp then some (a.side i,a.node i) else none,
    a.fin.subset fun _ h => by simpa using h⟩)

theorem Raw.equiv {a b : Raw T} (e : a.code = b.code) : a ≤ b := by
  classical
  have at_i (i) := congrArg (fun x : Code P I => x.2.val i) e
  have facts (i) (hi : i ∈ b.supp) : i ∈ a.supp ∧ a.side i = b.side i ∧ a.node i = b.node i := by
    have h := at_i i
    by_cases m : i ∈ a.supp
    · exact ⟨m,by simpa [code,m,hi] using h⟩
    · simp [code,m,hi] at h
  refine ⟨(congrArg Prod.fst e).le,fun i hi => (facts i hi).1,?_⟩
  intro i hi
  obtain ⟨_,hs,hn⟩ := facts i hi
  exact ⟨hs,by rw [hn]; exact (T i _).refl _ _⟩

abbrev ListName (ρ : Cardinal.{0}) (P I : Type) :=
  {s : Set (Index ρ × Code P I) // #s ≤ ρ}

namespace ListName
variable {X Y : Type}

theorem prod (inf : ℵ₀ ≤ τ) (hx : #X ≤ τ) (hy : #Y ≤ τ) : #(X × Y) ≤ τ := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' hx hy).trans_eq (mul_eq_self inf)

theorem option (inf : ℵ₀ ≤ τ) (hx : #X ≤ τ) : #(Option X) ≤ τ := by
  rw [mk_option]
  exact (add_le_add_left hx _).trans_eq (add_eq_left inf (one_le_aleph0.trans inf))

theorem cohen (inf : ℵ₀ ≤ τ) (hx : #X ≤ τ) (hy : #Y ≤ τ) :
    #(Cohen X Y) ≤ τ := by
  classical
  refine (mk_le_of_injective Cohen.describe_injective).trans ?_
  refine (mk_le_of_surjective List.toFinset_surjective).trans ?_
  exact (mk_list_le_max _).trans (max_le inf (prod inf hx (option inf hy)))

omit [Preorder P] in
theorem code_size (inf : ℵ₁ ≤ τ) (small : #P ≤ τ) (len : #I ≤ τ) :
    #(Code P I) ≤ τ := by
  have h := aleph0_lt_aleph_one.le.trans inf
  exact prod h small (cohen h len (prod h (mk_le_aleph0.trans h)
    (prod h ((mk_ord_toType _).le.trans inf) (mk_le_aleph0.trans h))))

omit [Preorder P] in
theorem count (inf : ℵ₁ ≤ τ) (le : ρ ≤ τ) (pow : τ ^ ρ = τ) (small : #P ≤ τ)
    (len : #I ≤ τ) : #(ListName ρ P I) ≤ τ := by
  have h := aleph0_lt_aleph_one.le.trans inf
  apply (mk_bounded_set_le _ _).trans
  exact (power_le_power_right (max_le
    (prod h ((mk_ord_toType _).le.trans le) (code_size inf small len)) h)).trans_eq pow

omit [Preorder P] in
/-- Schedule the raw lists cofinally often, before any side names are
chosen. Invalid entries are discarded at interpretation time. -/
theorem schedule (inf : ℵ₁ ≤ τ) (le : ρ ≤ τ) (pow : τ ^ ρ = τ) (small : #P ≤ τ)
    (len : #I ≤ τ) :
    ∃ book : Index τ → ListName ρ P I, ∀ w, ∀ a : Index τ, ∃ b ≥ a, book b = w := by
  classical
  have h := aleph0_lt_aleph_one.le.trans inf
  obtain ⟨e⟩ : Nonempty ((ListName ρ P I × Index τ) ↪ Index τ) :=
    (le_def _ _).mp ((prod h (count inf le pow small len)
      (mk_ord_toType _).le).trans_eq (mk_ord_toType _).symm)
  let blank : ListName ρ P I := ⟨∅,by rw [mk_eq_zero _]; exact zero_le⟩
  let book := Function.extend e Prod.fst (fun _ => blank)
  refine ⟨book,?_⟩
  intro w a
  have ex : ∃ b, a ≤ e (w,b) := by
    by_contra! lt
    let f : Index τ → Iio a := fun b => ⟨e (w,b),lt b⟩
    have inj : Function.Injective f := fun _ _ eq =>
      congrArg Prod.snd (e.injective (congrArg Subtype.val eq))
    exact (Index.small a).not_ge ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))
  obtain ⟨b,hb⟩ := ex
  exact ⟨_,hb,e.injective.extend_apply _ _ _⟩

variable [LinearOrder I] {D : Plan T}

/-- A bound for a dense presentation, even if there are many ways to
pad the functions outside the finite support. -/
theorem dense_size (inf : ℵ₁ ≤ τ) (small : #P ≤ τ) (len : #I ≤ τ) (S : Rules T) (A : Set I) :
    ∃ d : Set (Stage S A), #d ≤ τ ∧ ∀ p, ∃ q ∈ d, q ≤ p := by
  let f : Stage S A → Code P I := fun p => p.val.code
  choose r eq using fun x : range f => x.property
  refine ⟨range r,mk_range_le.trans ((mk_set_le _).trans (code_size inf small len)),?_⟩
  intro p
  let x : range f := ⟨f p,mem_range_self _⟩
  exact ⟨r x,mem_range_self _,Raw.equiv (eq x)⟩

def read (w : ListName ρ P I) (S : Rules T) (A : Set I) : StationaryName.Name ρ (Stage S A) :=
  fun k => ⨆ p : {p : Stage S A // (k,p.val.code) ∈ w.val}, cone p.val

def before (block : I → Index τ) (b : Index τ) := {i | block i < b}

/-- A maximal antichain for each membership bit gives a list of size
at most ρ. Above a single bound the same list reads the full name on
every prefix. -/
theorem cover_bound (reg : RegularHeight τ) (inf : ℵ₀ ≤ ρ) (lt : ρ < τ)
    (block : I → Index τ)
    (bound : ∀ t : Set D.Cond, t.Pairwise Incompatible → #t ≤ ρ) (x : StationaryName.Name ρ D.Cond) :
    ∃ w : ListName ρ P I, ∃ a : Index τ, ∀ b ≥ a,
      ∀ (init : IsLowerSet (before block b)) k,
        pull (D.restrictTo init) (w.read (prior D.terms (before block b)) (before block b) k)
          = x k := by
  choose t sub anti pred using fun k => antichain {p | (x k).atCond p}
  let U := Σ k, ↥(t k)
  have sz : #U ≤ ρ := by
    rw [mk_sigma]
    apply (sum_le_mk_mul_iSup _).trans
    rw [mk_ord_toType]
    apply (mul_le_mul' le_rfl _).trans_eq (mul_eq_self inf)
    exact ciSup_le' fun k => bound _ (anti k)
  let encode (u : U) := (u.1,u.2.val.val.code)
  let w : ListName ρ P I := ⟨range encode,mk_range_le.trans sz⟩
  let s := ⋃ u : U, u.2.val.val.supp
  have hs : #s ≤ ρ := Delta.union_bound inf sz fun u =>
    (lt_aleph0_iff_set_finite.mpr u.2.val.val.fin).le.trans inf
  obtain ⟨a,bound⟩ := reg.strict_bound (hs.trans_lt lt) (fun i => block i.val)
  refine ⟨w,a,?_⟩
  intro b ba init k
  rw [read,pull_join]
  simp_rw [D.prefix_cone init]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨q,⟨⟨j,y⟩,eq⟩⟩
    have eqk : j = k := congrArg Prod.fst eq
    subst j
    apply le_cone.mpr
    have le : q.val ≤ y.val.val := Raw.equiv (congrArg Prod.snd eq).symm
    exact (x k).down le (sub _ y.property)
  · intro p hp
    apply (some_at ..).mpr
    intro q qp
    obtain ⟨r,hr,v,vq,vr⟩ := pred k q ((x k).down qp hp)
    have dom : r.val.supp ⊆ before block b := by
      intro i hi
      exact (bound ⟨i,mem_iUnion.mpr ⟨⟨k,r,hr⟩,hi⟩⟩).trans_le ba
    let u : D.Prefix (before block b) :=
      ⟨r.val,r.property.change (fun _ hi => (prior_eq _ (dom hi)).symm),dom⟩
    have mem : (k,u.val.code) ∈ w.val := ⟨⟨k,r,hr⟩,rfl⟩
    exact ⟨v,vq,⟨u,mem⟩,fun a av => ⟨a,le_rfl,av.trans vr⟩⟩

theorem cover (reg : RegularHeight τ) (inf : ℵ₀ ≤ ρ) (lt : ρ < τ)
    (block : I → Index τ)
    (ccc : CCC D.Cond) (x : StationaryName.Name ρ D.Cond) :
    ∃ w : ListName ρ P I, ∃ a : Index τ, ∀ b ≥ a,
      ∀ (init : IsLowerSet (before block b)) k,
        pull (D.restrictTo init) (w.read (prior D.terms (before block b)) (before block b) k)
          = x k :=
  cover_bound reg inf lt block
    (fun t h => (mk_le_aleph0_iff.mpr (ccc t h).to_subtype).trans inf) x

end ListName
end Continuum.Iteration
end
