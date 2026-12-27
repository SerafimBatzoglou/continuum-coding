import OmegaAD.Append

/-! The concrete finite-support order preserves every protected
derived product, at all cuts of the iteration. -/
noncomputable section
namespace OmegaAD.FS
open Continuum Forcing Selection Set Cardinal Tree Value Pattern
variable {e : Table} {T : I → Ground} {S : Rules} {N : Next} {i : J}

def GroundCC (e : Table) (T : I → Ground) :=
  ∀ D : Roots T, source e D.support → ChainCondition ℵ₁ D.Cond

def tasks (e : Table) (T : I → Ground) (N : Next) : Next :=
  fun i U => work e T (N i U)

theorem ccc {P : Type} [Preorder P] (h : Roots.Preserves e T P) : ChainCondition ℵ₁ P := by
  let v : Fin 1 → I := fun _ => nat 0
  have m : StrictMono v := by intro a b k; exact ((Subsingleton.elim a b).not_lt k).elim
  let D := origin (T := T) m
  have r : Rule (source e) := rule_ground _ _ _
  have c : D.support.card = 1 := supp_card m
  exact cc_left (h D (r.small _ D.nonempty (by omega)))

theorem prior_cc (base : GroundCC e T)
    (ih : ∀ j < i, Roots.Preserves e T (Stage S (Iic j))) :
    Roots.Preserves e T (Before S i) :=
  fun D ok => before_cc (cc_limit (IsLowerSet.Iio _) (base D ok) (fun j k => ih j k D ok))

theorem inclusive (as61 : AS61) (base : GroundCC e T)
    (h : Planned (tasks e T N) S) (i : J) : Roots.Preserves e T (Stage S (Iic i)) := by
  induction i using (wellFounded_lt (α := J)).induction with
  | h i ih =>
    have pr := prior_cc base ih
    intro D ok
    exact cc_succ h (pr D ok) (work_product as61 (cp_cc (ccc pr))
      pr.protectedTrees (N i (prior S i)) D ok)

theorem preserves (as61 : AS61) (base : GroundCC e T) (h : Planned (tasks e T N) S)
    (A : Set J) (lo : IsLowerSet A) : Roots.Preserves e T (Stage S A) :=
  fun D ok => cc_limit lo (base D ok) (fun j _ => inclusive as61 base h j D ok)

theorem earlier_cc (as61 : AS61) (base : GroundCC e T) (h : Planned (tasks e T N) S)
    (i : J) : ChainCondition ℵ₁ (Before S i) :=
  ccc (prior_cc base (i := i) (fun j _ => inclusive as61 base h j))

abbrev Final (S : Rules) := Stage S univ

def restrictTo (S : Rules) (i : J) : Projection (Final S) (Before S i) :=
  toBefore S (subset_univ _)

theorem final_cc (as61 : AS61) (base : GroundCC e T) (h : Planned (tasks e T N) S) :
    Roots.Preserves e T (Final S) := preserves as61 base h _ (fun _ _ _ _ => mem_univ _)

end OmegaAD.FS
