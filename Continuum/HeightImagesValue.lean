import Continuum.HeightComputation

/-! # Finite-height tuple comparisons and their arbitrary ordinal images -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
def Reads (R : BRel m) (r : Binary P) :=
  ∀ ⦃Γ : Type 1⦄ ⦃C : Context m Γ⦄ ⦃a b : Γ → (V m)⦄ (A : C.Ref a) (B : C.Ref b) (v : C.Slot → Obj P),
    truth (R.check A B).formula v = r (v A.slot) (v B.slot)

namespace Reads
variable {R S : BRel m} {r s : Binary P}

theorem lt : Reads (m := m) BRel.lt (fun x y : Obj P => x ∈ᴮ y) := fun _ _ _ _ _ _ _ => t_mem ..
theorem eq : Reads (m := m) BRel.eq (fun x y : Obj P => x =ᴮ y) := fun _ _ _ _ _ _ _ => t_eq ..

theorem flip (h : Reads R r) : Reads R.flip (fun x y => r y x) :=
  fun _ _ _ _ x y v => h y x v

theorem and (h : Reads R r) (g : Reads S s) :
    Reads (R.and S) (fun x y => r x y ⊓ s x y) := by
  intro Γ C a b x y v
  simp only [BRel.and,Context.Bounded.and,t_and,h x y,g x y]

theorem or (h : Reads R r) (g : Reads S s) :
    Reads (R.or S) (fun x y => r x y ⊔ s x y) := by
  intro Γ C a b x y v
  simp only [BRel.or,Context.Bounded.or,truth_or,h x y,g x y]

theorem proj (h : Reads R r) (k : Bool) : Reads (R.proj k) (project k r) := by
  intro Γ C a b x y v
  unfold Reads at h
  cases k <;> simp only [BRel.proj,Context.Ref.bex,Context.Bounded.and,Context.Ref.pair,
    truth_exists,t_and,truth_pair,h,Context.Ref.up,Context.last,Language.Matrix.add_none,
    Language.Matrix.add_some,project,Bool.false_eq_true,ite_false,ite_true]

theorem neg (h : Reads R r) : Reads R.neg (fun x y => (r x y)ᶜ) := by
  intro Γ C a b x y v
  simp only [BRel.neg,Context.Bounded.neg,t_neg,h x y]

end Reads



theorem reads_lex (P : Type) [Preorder P] [Nonempty P] : Reads (m := m) Tagged.order (lex P) :=
  (((Reads.lt.proj false).flip.proj false).flip).or
    ((((Reads.eq.proj false).flip.proj false).flip).and
      (((Reads.lt.proj true).flip.proj true).flip))

def orderType (m : ℕ) (r : Binary P) (A B : Obj P) :=
  ordinalValue B ⊓ ⨆ f : Candidates (base m) P, isoGraph r A B f.val

section
variable {Γ : Type 1} {C : Context m Γ} {a b g : Γ → (V m)} (A : C.Ref a) (B : C.Ref b)
    (F : C.Ref g) (v : C.Slot → Obj P)

theorem bij_value :
    truth (F.bij A B).formula v = bij (v A.slot) (v B.slot) (v F.slot) := by
  simp only [Context.Ref.bij,Context.Bounded.and,Context.Ref.ball,Context.Ref.bex,
    Context.Ref.link,Context.Ref.eq,Context.Bounded.imp,Context.Ref.up,Context.last,
    truth_exists,truth_link,truth_imp,truth,Language.Matrix.add_none,Language.Matrix.add_some]
  rfl

theorem image_value {a' b' : Γ → (V m)} (X : C.Ref a') (Y : C.Ref b') :
    truth (F.imageLt B X Y).formula v = imageLt (v B.slot) (v F.slot) (v X.slot) (v Y.slot) := by
  simp only [Context.Ref.imageLt,Context.Ref.bex,Context.Bounded.and,
    Context.Ref.link,Context.Ref.inside,Context.Ref.up,Context.last,truth_exists,truth_link,truth,
    Language.Matrix.add_none,Language.Matrix.add_some]
  rfl

theorem type_value {R : BRel m} {r : Binary P} (rd : Reads R r) :
    cert (base m) v (R.typeCheck A B).formula = orderType m r (v A.slot) (v B.slot) := by
  have inf := aleph0_le_aleph (m : Ordinal.{0})
  unfold Reads at rd
  simp only [BRel.typeCheck,Context.Code.and,Context.any,Context.Bounded.code,
    cert_and _ inf,cert_fromBounded _ inf,cert_ex _ inf,Context.Ref.ord,truth_ordinal,
    Context.Bounded.and,Context.Ref.bij,Context.Ref.ball,Context.Bounded.iff,Context.Bounded.congr,
    Context.Bounded.imp,truth_imp,truth,rd,Context.Ref.imageLt,Context.Ref.bex,Context.Ref.link,
    Context.Ref.eq,Context.Ref.inside,truth_exists,truth_link,Context.Ref.up,Context.last,
    Language.Matrix.add_none,Language.Matrix.add_some]
  rfl

end

variable {A B D' F G : Obj P} {r : Binary P}
open SmallName.Compiled (onto from_source rigid_images)

theorem type_inclusion (f : (orderType m r A B).atCond p) (g : (orderType m r A D').atCond p)
    (l : q ≤ p) (m : (x ∈ᴮ B).atCond q) : (x ∈ᴮ D').atCond q := by
  have b := ((Internal.ordinal_iff ..).mp f.1).1
  have d := ((Internal.ordinal_iff ..).mp g.1).1
  apply Value.regular
  intro v z
  obtain ⟨r,h,F,e⟩ := (some_at ..).mp f.2 v (z.trans l)
  obtain ⟨s,k,G,e'⟩ := (some_at ..).mp g.2 r (h.trans (z.trans l))
  have sq := k.trans (h.trans z)
  obtain ⟨u,i,y,a⟩ := onto e.1 k (Value.down _ sq m)
  obtain ⟨n,t,w,a'⟩ := from_source e'.1 i a.src
  have np := t.trans (i.trans (sq.trans l))
  have eq := rigid_images (Value.down _ (t.trans (i.trans k)) e) (Value.down _ (t.trans i) e')
    (fun _ _ _ j => b _ _ _ (j.trans np)) (fun _ _ _ j => d _ _ _ (j.trans np))
    le_rfl (a.down t) a'
  exact ⟨n,t.trans (i.trans (k.trans h)),mem_subst (eq_flip eq) (eq_refl _ _) a'.tgt⟩

theorem type_unique (f : (orderType m r A B).atCond p) (g : (orderType m r A D').atCond p) :
    (B =ᴮ D').atCond p :=
  (Internal.eq_iff ..).mpr fun _ _ l => ⟨type_inclusion f g l,type_inclusion g f l⟩

abbrev bothCtx (m : ℕ) : Context m (V m × V m) :=
  ⟨Bool,fun z i => if i then z.2 else z.1⟩

def lhs : (bothCtx m).Ref Prod.fst := ⟨false,fun _ => rfl⟩
def rhs : (bothCtx m).Ref Prod.snd := ⟨true,fun _ => rfl⟩

theorem from_ground_type {R : BRel m} (rd : Reads R r) (a b : (V m))
    (h : R.TypeOf a b) (p : P) : (orderType m r (liftV P a) (liftV P b)).atCond p := by
  have e := cert_ground _ _ (((R.typeCheck (lhs (m := m)) rhs).correct (a,b)).mpr h) p
  rw [type_value lhs rhs _ rd] at e
  exact e

theorem orderType_replace {R : BRel m} (rd : Reads R r)
    (h : (orderType m r A B).atCond p) (e : (B =ᴮ D').atCond p) :
    (orderType m r A D').atCond p := by
  let v : (bothCtx m).Slot → Obj P := fun i => if i then B else A
  let w : (bothCtx m).Slot → Obj P := fun i => if i then D' else A
  change (orderType m r (v lhs.slot) (v rhs.slot)).atCond p at h
  change (orderType m r (w lhs.slot) (w rhs.slot)).atCond p
  rw [← type_value lhs rhs _ rd] at h ⊢
  refine cert_subst _ h ?_
  rintro (_|_)
  · exact eq_refl _ _
  · exact e

theorem Computes.typeOf {Γ : Type 1} {C : Context m Γ} {a b : Γ → (V m)}
    {s : C.Term a} {v : C.Slot → Obj P} {R : BRel m} (rd : Reads R r)
    (valid : ∀ γ z, R.TypeOf (a γ) z ↔ z = b γ)
    {A B : (V m)} (m : Computes s v (liftV P A) p) (h : R.TypeOf A B) :
    Computes (s.typeOf R valid) v (liftV P B) p := by
  refine ⟨liftV_packed _,fun z q l => ?_⟩
  simp only [Context.Term.typeOf]
  rw [((m.down l).up id z.val).use]
  simp only [Context.Code.congr]
  rw [type_value ((C.bind id).known (fun z => a z.1)) ((C.last id).keep (fun z => a z.1)) _ rd]
  have g := from_ground_type rd A B h q
  exact ⟨fun u => type_unique u g,fun e => orderType_replace rd g (eq_flip e)⟩

end Continuum.FiniteHeight.Values
end
