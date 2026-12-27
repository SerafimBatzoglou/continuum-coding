import OmegaAD.Candidate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

noncomputable section
namespace OmegaAD.Tree
open Continuum Value Forcing Logic Pattern StationaryName Cardinal
variable {P : Type} [Preorder P] {p q : P} {e : Table} {T : I → Ground} {f : Paint}
  {C : Forcing.Name P} {a b c d z : I} {s t u v : S}

attribute [-instance] bSet.decidable_eq_𝔹 in
theorem four (cp : ClosurePoints ℵ₁ P) (r : Protected e T P) (paint : Paints e T f)
    (h : (valid tests C).atCond p) (k : Four a b c d)
    (ha : occurs e T C p a s) (hb : occurs e T C p b t)
    (hc : occurs e T C p c u) (hd : occurs e T C p d v) :
    Q (column C p) a b c d ↔ source e (s ∪ t ∪ u ∪ v) := by
  let w : Vec I 4 := ![a,b,c,d]
  let g : Fin 4 → S := ![s,t,u,v]
  have m : StrictMono w := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact k.1
    · exact k.2.1
    · exact k.2.2
  have occ (i : Fin 4) : occurs e T C p (w i) (g i) := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have data := compare_support cp r paint h (by decide) (by decide) m occ
  rw [at_four w (column C p)] at data
  refine data.trans (iff_of_eq (congrArg (source e) ?_))
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ,true_and,Finset.mem_union]
  simp [Fin.exists_fin_succ,g,or_assoc]

theorem five (cp : ClosurePoints ℵ₁ P) (r : Protected e T P) (paint : Paints e T f)
    (h : (valid tests C).atCond p) (k : Four a b c d) (dz : d < z)
    (ha : occurs e T C p a s) (hb : occurs e T C p b s)
    (hc : occurs e T C p c s) (hd : occurs e T C p d s)
    (hz : occurs e T C p z s) : ¬source e s := by
  let w : Vec I 5 := ![a,b,c,d,z]
  have m : StrictMono w := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact k.1
    · exact k.2.1
    · exact k.2.2
    · exact dz
  have occ (i : Fin 5) : occurs e T C p (w i) s := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact hz
  have su : Finset.univ.biUnion (fun _ : Fin 5 => s) = s := by
    ext x
    simp
  have data := compare_support cp r paint h (by decide) (by decide) m (s := fun _ => s) occ
  rw [su] at data
  intro g
  have lt := (rule h.1).bound _ (data.mpr g)
  rw [supp_card m] at lt
  contradiction

def frame (cp : ClosurePoints ℵ₁ P) (r : Protected e T P) (paint : Paints e T f)
    (pr : Primal e T P) (h : (valid tests C).atCond p) : Frame P p where
  base := source e
  target := column C
  root := rule_ground _ _ _
  rule l := rule (Value.down _ l h.1)
  occ := occurs e T C
  down := by
    rintro _ _ _ _ l ⟨D,g,w,⟨i⟩⟩
    exact ⟨D,g,w,⟨i.down l⟩⟩
  total l := occurs_dense pr (valid_down h l)
  nonempty := by
    rintro _ _ _ _ ⟨D,rfl,_⟩
    exact D.nonempty
  one := by
    rintro _ _ _ _ ⟨D,rfl,k,_⟩
    exact k
  four k := four cp r paint (valid_down h k)
  five k := five cp r paint (valid_down h k)

theorem compare (cp : ClosurePoints ℵ₁ P) (r : Protected e T P)
    (paint : Paints e T f) (pr : Primal e T P) (sv : Survive e T P) :
    Comparison (valid (P := P) tests) e where
  witness := ⟨_,certificate paint sv⟩
  frames := fun _ p h =>
    ⟨frame cp r paint pr h,rfl,reads _ p,codes_at h.2.1⟩

end OmegaAD.Tree
