import OmegaAD.CSTheorems

/-! The recursion uses only the earlier relations, with the fixed
plans as its carriers. The fallback order is never used. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Cardinal OmegaAD.Tree Neutral.Long Set
open scoped Classical

abbrev Earlier (i : J) := ∀ j : J, j < i → Preorder (Pair j)
abbrev upto {i : J} (f : Earlier i) : Preorder (Prior i) where
  le p q := ∀ j, ∀ l : j < i, (f j l).le (p.view j) (q.view j)
  le_refl _ j l := (f j l).le_refl _
  le_trans _ _ _ h k j l := (f j l).le_trans _ _ _ (h j l) (k j l)

abbrev Slot (e : Table) (T : I → Ground) (B : J → Page) (i : J)
    [Preorder (Prior i)] := Code (active e T (request (B i) i)) (request (B i) i)

@[instance_reducible] def build (e : Table) (T : I → Ground) (B : J → Page)
    (i : J) (f : Earlier i) : Preorder (Pair i) := by
  let _ := upto f
  exact if h : Nonempty (Slot e T B i) then h.some.order else Preorder.lift (fun _ => (0 : ℕ))

@[instance_reducible] def iterate (e : Table) (T : I → Ground) (B : J → Page) : Program :=
  (wellFounded_lt (α := J)).fix (C := fun i => Preorder (Pair i)) (build e T B)

variable {e : Table} {T : I → Ground} {B : J → Page}

theorem run (as61 : AS61) (h : Preservation) (ch : Prepare.CH) (g : Prepare.GCH1)
    (base : FS.GroundCC e T) (B : J → Page) (i : J) :
    let W := iterate e T B
    Written e T B W i ∧ @Quiet (Prior i) (W.before i) ∧ Display e T W i := by
  let W := iterate e T B
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have ok : Iterates e T W (Iio i) := ⟨base,IsLowerSet.Iio _,fun j l => (ih j l).2.2⟩
    obtain ⟨s,pr⟩ := keep h ch g ok
    let _ := W.before i
    have a : Nonempty (Slot e T B i) :=
      encode s.cc (plan_size _) (label_size s.cc (plan_size _)) _
    have w : Written e T B W i := by
      let f : Earlier i := fun j _ => W j
      have eq : W i = build e T B i f := WellFounded.fix_eq _ _ _
      refine ⟨a.some,?_⟩
      rw [eq,build,dite_eq_left a]
    exact ⟨w,s.old,display as61 s pr w⟩

theorem exact_size : #Final = Forcing.Lambda := by
  apply le_antisymm (plan_size univ)
  let f (i : J) : Final :=
    ⟨fun j => if j = i then some i else none,by
      apply (countable_singleton i).mono
      intro j k
      by_contra l
      exact k (ite_eq_right (show j ≠ i from l)),subset_univ _⟩
  have inj : Function.Injective f := by
    intro i j m
    by_contra ne
    have v : (f i).val i = (f j).val i := by rw [m]
    simp [f,ne] at v
  exact (mk_ord_toType _).ge.trans (mk_le_of_injective inj)

end OmegaAD.CS
