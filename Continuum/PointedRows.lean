import Continuum.PointedPaths

/-! # Local alternatives for every name satisfying the pointed formula -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)
open Pointed (origin pairs)
open Template.Boolean (rowCert powerDomain topSet smallDomain)
variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}


theorem empty_value (X : C.Ref a) (v : C.Slot → Obj P) :
    cert (base m) v (Pointed.isEmpty X).formula = v X.slot =ᴮ Template.Boolean.z P := by
  simp only [Pointed.isEmpty,Context.Code.congr,Context.Bounded.code,cert_fromBounded _ (Tower.inf m)]
  exact Template.Boolean.empty_truth v X.slot

def writesPairs (m : ℕ) (r s : Obj P) :=
  ⨅ i : Points m, ⨅ j, reads (relation m r i j) (lit (pairAt s i j))

theorem decoder_general (cap : Collects (base m) P) (k : C.Ref (fun _ => top m))
    (s : C.Ref a) (x : C.Ref b) (hk : v k.slot = topSet P m) :
    cert (base m) v (Pointed.decoder k s x).formula = ⨆ r : Candidates (base m) P,
      writesPairs m r.val (v s.slot) ⊓ (collapseValue m r.val (v x.slot) ⊔
        (defect (relation m r.val) ⊓ v x.slot =ᴮ Template.Boolean.z P)) := by
  simp only [Pointed.decoder,Context.Code.congr,
    Context.any,cert_ex _ (Tower.inf _),Context.Code.and,cert_and _ (Tower.inf _),
    Context.Code.or,cert_or]
  apply iSup_congr
  intro r
  have e : add v r.val (k.up id).slot = topSet P m := hk
  erw [named_value cap _ _ _ e,valid_value _ _ _ e,bad_value cap _ _ e,empty_value]
  rfl

theorem decoder_value (cap : Collects (base m) P) (s x : Obj P) :
    rowCert m (Pointed.formula m) s x = ⨆ r : Candidates (base m) P,
      writesPairs m r.val s ⊓ (collapseValue m r.val x ⊔
        (defect (relation m r.val) ⊓ x =ᴮ Template.Boolean.z P)) :=
  decoder_general (C := Pointed.inputs m) (a := Prod.fst) (b := Prod.snd)
    (v := entry (topSet P m) s x) cap ⟨.k,fun _ => rfl⟩ ⟨.b,fun _ => rfl⟩
      ⟨.x,fun _ => rfl⟩ rfl

def Presents (p : P) (R : α → α → Value P) (S : α → α → Value P) : Prop :=
  ∀ i j, Same p (R i j) (S i j)

theorem writes_iff :
    (writesPairs m r s).atCond p ↔ Presents p (relation m r) (pairAt s) := by
  simp only [writesPairs,all_at,reads_iff,Presents]

omit [Nonempty P]
variable {R S T : α → α → Value P}

theorem Presents.refl (p : P) (R : α → α → Value P) : Presents p R R :=
  fun _ _ _ _ => Iff.rfl

theorem Presents.mono (h : Presents p R S) (l : q ≤ p) : Presents q R S :=
  fun i j _ b => h i j _ (b.trans l)

theorem Presents.rev (h : Presents p R S) : Presents p S R := fun i j q b => (h i j q b).symm

theorem Presents.join (h : Presents p R S) (a : Presents p S T) : Presents p R T :=
  fun i j q b => (h i j q b).trans (a i j q b)

theorem Presents.bad (h : Presents p R S) (d : (defect R).atCond p) :
    (defect S).atCond p := by
  intro q l
  obtain ⟨t,b,g|g⟩ := d q l
  · refine ⟨t,b,.inl ?_⟩
    simp only [extFailure,some_at,inf_at,all_at,Compiled.agree_at] at g ⊢
    intro u c
    obtain ⟨w,z,i,f⟩ := g u c
    refine ⟨w,z,i,?_⟩
    intro e a
    obtain ⟨k,m,j,n,s⟩ := f e a
    refine ⟨k,m,j,n,fun r y v => ?_⟩
    have yp := v.trans (m.trans (a.trans (z.trans (c.trans (b.trans l)))))
    exact (h r i y yp).symm.trans ((s r y v).trans (h r j y yp))
  · refine ⟨t,b,.inr ?_⟩
    simp only [downSequence,some_at,inf_at,all_at,imp_at] at g ⊢
    intro u c
    obtain ⟨w,z,f,e,a⟩ := g u c
    refine ⟨w,z,f,e,fun n i j v k x y d m => ?_⟩
    exact (h j i y (d.trans (k.trans (z.trans (c.trans (b.trans l)))))).mp (a n i j v k x y d m)

end Continuum.FiniteHeight.Values
end
