import OmegaAD.ProjectedSyntax

/-! Actual Boolean truth on arbitrary arguments of the compiled
bounded matrix with its one finite universal prefix. -/
noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Projection.BV
open Continuum Value Language Logic Forcing SmallName Model
variable {P : Type} [Preorder P] [Nonempty P] {p : P} {k : ℕ}
  {X Y X' Y' : Obj P} (R : Rel k)

def relates (b h : Obj P) :=
  ⨅ f, truth R (args (K P) b h f)

def holds (X : Obj P) :=
  ⨅ u, ⨅ v, ⨅ w, ⨅ f, truth (compile R) (assign (K P) X u v w f)

def get (n : ℕ) (X : Obj P) := write (decode n (trace X))

theorem subst (x : (X =ᴮ X').atCond p) (y : (Y =ᴮ Y').atCond p)
    (h : (relates R X Y).atCond p) : (relates R X' Y').atCond p := by
  refine (all_at ..).mpr fun f => truth_subst R ((all_at ..).mp h f) ?_
  rintro (_|_|_|_)
  · exact eq_refl _ _
  · exact x
  · exact y
  · exact eq_refl _ _

theorem eval (X : Obj P) :
    holds R X = (formula false).truth (K P) X ⊓ relates R (get 1 X) (get 2 X) := by
  apply Value.ext
  intro p
  simp only [holds,compile,truth,truth_imp,truth_rename,restrictA,restrictB,restrictH,
    restrictR,all_at,inf_at,imp_at]
  constructor
  · intro h
    refine ⟨(all_at ..).mpr fun u => (h u u u (fun _ => X)).1,(all_at ..).mpr fun f => ?_⟩
    exact (h (fun _ => X) (choose 1 X) (choose 2 X) f).2 p le_rfl
      ⟨chosen _ _ _,chosen _ _ _⟩
  · intro h u v w f
    refine ⟨(all_at ..).mp h.1 u,fun q l m => ?_⟩
    have b := exact_set (n := 1) (X := X) (u := v) m.1
    have c := exact_set (n := 2) (X := X) (u := w) m.2
    exact (all_at ..).mp (subst R (eq_flip b) (eq_flip c) (Value.down _ l h.2)) f

theorem congruent (h : (X =ᴮ Y).atCond p) (m : (holds R X).atCond p) :
    (holds R Y).atCond p := by
  simp only [holds,all_at] at m ⊢
  intro u v w f
  apply truth_subst _ (m u v w f)
  rintro (i|i)
  · cases i with
    | height => exact eq_refl _ _
    | set => exact h
    | u _ => exact eq_refl _ _
  · exact eq_refl _ _

def family (P : Type) [Preorder P] [Nonempty P] : Obj P :=
  bSet.mk (Forcing.Name P) write (fun A => holds R (write A))

theorem member (X : Obj P) : (X ∈ᴮ family R P) = holds R X := by
  apply Value.ext
  intro p
  constructor
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,k,_,m,e⟩ := (raw_member ..).mp h q l
    exact ⟨r,k,congruent R (eq_flip e) m⟩
  · intro h
    have v := h
    rw [eval] at v
    have t := unpack (Model.subset v.1)
    apply (raw_member ..).mpr
    exact fun q l => ⟨q,le_rfl,trace X,Value.down _ l (congruent R t h),Value.down _ l t⟩

end OmegaAD.Projection.BV
