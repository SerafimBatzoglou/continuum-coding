import Continuum.ColumnComparison
import Continuum.HeightBinders

/-! # The ground witnesses for canonical table columns -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}

open Set StationaryName
open SmallName.Compiled (Maps from_source onto compare_images image_iff)
variable {ρ η : Cardinal.{0}} {A B F G x y z : Obj P}
    {i j k : Continuum.Index ρ} {b : Table.Address ρ}

theorem column_value {Γ : Type 1} {C : Context m Γ} {a b x y g : Γ → V m}
    (F : C.Ref a) (B : C.Ref b) (X : C.Ref x) (Y : C.Ref y) (G : C.Ref g)
    (v : C.Slot → Obj P) :
    truth (F.column B X Y G).formula v =
      isoGraph (imageLt (v B.slot) (v F.slot)) (v X.slot) (v Y.slot) (v G.slot) := by
  simp only [Context.Ref.column,Context.Bounded.and,t_and,bij_value,Context.Ref.ball,
    Context.Bounded.iff,Context.Bounded.congr,Context.Bounded.imp,truth_imp,truth,Context.Ref.imageLt,Context.Ref.bex,Context.Ref.link,
    Context.Ref.inside,truth_exists,truth_link,
    Context.Ref.up,Context.last,Language.Matrix.add_none,Language.Matrix.add_some]
  rfl

theorem transfer {Γ : Type 1} {C : Context m Γ} {g : Γ → Prop} (f : C.Bounded g)
    (a : Γ) (h : g a) (v : C.Slot → Obj P) (p : P)
    (e : ∀ i, (liftV P (C.env a i) =ᴮ v i).atCond p) :
    (truth f.formula v).atCond p :=
  truth_subst f.formula ((ground_matrix f.formula (C.env a) p).mpr ((f.correct a).mpr h)) e

theorem lift_point (h : ρ ≤ base m) (i : Continuum.Index ρ) (p : P) :
    (liftV P ((Codec.ordinal h).val i) =ᴮ pointAt P i).atCond p := by
  rw [at_rank]
  exact liftV_ord _ ((lt_ord.mp (Continuum.Index.rank_lt i)).le.trans h) p

theorem lift_target (h : ρ ≤ base m) (b : Table.Address ρ) (p : P) :
    (liftV P (Columns.target h b).bound =ᴮ pointAt P b.val).atCond p := by
  rw [at_rank]
  exact liftV_ord _ ((Order.lt_succ_iff.mp (lt_ord.mp (Continuum.Index.rank_lt b.val))).trans h) p

variable {h : ρ ≤ base m} {f : V m} {e : Table.Enum b}

theorem enum_lift (hf : Columns.Enumerates h f e) (p : P) :
    (enumeration b (liftV P f)).atCond p := by
  let D : Context m (ULift.{1} Unit) :=
    ⟨Fin 3,fun _ => ![f,Codec.carrier h,(Columns.target h b).bound]⟩
  let F : D.Ref (fun _ => f) := ⟨0,fun _ => rfl⟩
  let A : D.Ref (fun _ => Codec.carrier h) := ⟨1,fun _ => rfl⟩
  let B : D.Ref (fun _ => (Columns.target h b).bound) := ⟨2,fun _ => rfl⟩
  let v : Fin 3 → Obj P := ![liftV P f,ground P ρ.ord,pointAt P b.val]
  have E : ∀ i : Fin 3, (liftV P (D.env ⟨()⟩ i) =ᴮ v i).atCond p := by
    intro i
    fin_cases i
    · exact eq_refl _ _
    · exact liftV_ord _ ((card_ord ρ).le.trans h) p
    · exact lift_target h b p
  have H := ((Segment.whole h).bij_iff (Columns.target h b) f).mpr ⟨e,hf⟩
  have u := transfer (F.bij A B) ⟨()⟩ H v p E
  rw [bij_value] at u
  exact u

theorem column_lift (hf : Columns.Enumerates h f e) (i : Continuum.Index ρ) (p : P) :
    ∃ G : Candidates (base m) P, (columnGraph b (liftV P f) i (Table.column e i) G.val).atCond p := by
  let j := Table.column e i
  obtain ⟨g,H⟩ := (Columns.correct h hf i j).mpr rfl
  let D : Context m (ULift.{1} Unit) :=
    ⟨Fin 5,fun _ => ![f,(Columns.target h b).bound,(Codec.ordinal h).val i,
      (Codec.ordinal h).val j,g]⟩
  let F : D.Ref (fun _ => f) := ⟨0,fun _ => rfl⟩
  let B : D.Ref (fun _ => (Columns.target h b).bound) := ⟨1,fun _ => rfl⟩
  let X : D.Ref (fun _ => (Codec.ordinal h).val i) := ⟨2,fun _ => rfl⟩
  let Y : D.Ref (fun _ => (Codec.ordinal h).val j) := ⟨3,fun _ => rfl⟩
  let G : D.Ref (fun _ => g) := ⟨4,fun _ => rfl⟩
  let v : Fin 5 → Obj P := ![liftV P f,pointAt P b.val,pointAt P i,pointAt P j,liftV P g]
  have E : ∀ k : Fin 5, (liftV P (D.env ⟨()⟩ k) =ᴮ v k).atCond p := by
    intro k
    fin_cases k
    · exact eq_refl _ _
    · exact lift_target h b p
    · exact lift_point h i p
    · exact lift_point h j p
    · exact eq_refl _ _
  have u := transfer (F.column B X Y G) ⟨()⟩ H v p E
  rw [column_value] at u
  exact ⟨⟨_,liftV_packed g⟩,u⟩

end Continuum.FiniteHeight.Values
end
