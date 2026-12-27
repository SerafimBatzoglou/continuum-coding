import OmegaAD.Prime

/-! Positive natural labels at level zero do not name legal nodes.
They give independent bits, including when the scheduled tree is active. -/
noncomputable section
namespace OmegaAD.FS
open Continuum Selection Set Cardinal Tree Value Pattern Forcing Preparation
variable {e : Table} {T : I → Ground} {S : Rules} {N : Next}

def slot (i : J) (n : ℕ) : J × Node := (i,nat 0,n+1)

theorem free_bit (n : ℕ) : ¬ Label (nat 0) (n+1) := fun t => Nat.succ_ne_zero n (t rfl)

theorem separate (h : Planned (tasks e T N) S) (p : Final S) {i j : J} (ne : i ≠ j) :
    ∃ q ≤ p, ∃ n, q.val.val (slot i n) = some 1 ∧ q.val.val (slot j n) = some 0 := by
  obtain ⟨n,m⟩ := (p.val.fin.image (fun z => z.2.2.pred)).exists_notMem
  have fresh (i : J) : slot i n ∉ p.val.supp := fun g => m ⟨slot i n,g,rfl⟩
  obtain ⟨r,l,w⟩ := put_exists h p _ 1 (fresh i) (fun t => (free_bit n t).elim)
  have a : r.val.val (slot i n) = some 1 := by rw [w]; exact put_val ..
  have b : slot j n ∉ r.val.supp := by
    rw [w]
    simpa [put,Cohen.supp,slot,ne.symm] using fresh j
  obtain ⟨q,k,u⟩ := assign h r _ 0 b (fun t => (free_bit n t).elim)
  exact ⟨q,k.trans l,n,Partial.mono k a,u⟩

def real (S : Rules) (i : J) (n : ℕ) : Value (Final S) :=
  close fun p => p.val.val (slot i n) = some 1

def ManyReals (P : Type) [Preorder P] :=
  ∃ F : J → ℕ → Value P, ∀ i j, i ≠ j → (⨅ n, bi (F i n) (F j n)) = ⊥

theorem lower (h : Planned (tasks e T N) S) : ManyReals (Final S) := by
  refine ⟨real S,?_⟩
  intro i j ne
  apply Value.ext
  intro p
  refine iff_of_false ?_ id
  intro t
  obtain ⟨q,l,n,a,b⟩ := separate h p ne
  have u : (real S i n).atCond q := fun r k => ⟨r,le_rfl,Partial.mono k a⟩
  have v := ((bi_at.mp ((all_at ..).mp t n)) q l).mp u
  obtain ⟨r,k,g⟩ := v q le_rfl
  exact zero_ne_one (Option.some.inj ((Partial.mono k b).symm.trans g))

theorem upper (cc : ChainCondition ℵ₁ (Final S)) :
    Enumerates (Final S) ℵ₀ Forcing.Lambda ∧ Enumerates (Final S) ℵ₁ Forcing.Lambda := by
  have k := count_names (cc_up cc) (DenseSize.of_size (stage_size S univ))
  refine ⟨Enumerates.nice (le_trans ?_ k),Enumerates.nice k⟩
  obtain ⟨f⟩ : Nonempty (Index ℵ₀ ↪ I) := (le_def _ _).mp
    ((mk_ord_toType _).trans_le (aleph0_lt_aleph_one.le.trans_eq (mk_ord_toType _).symm))
  let g := fun F : Index ℵ₀ → Value (Final S) => Function.extend f F (fun _ => ⊥)
  apply mk_le_of_injective (f := g)
  intro a b e
  funext x
  exact (f.injective.extend_apply a _ x).symm.trans
    ((congrFun e (f x)).trans (f.injective.extend_apply b _ x))

end OmegaAD.FS
