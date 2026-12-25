import Continuum.GuardedTruth
import Continuum.OrdinalCuts

/-! # Boolean interpretation of the one-witness compiler -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}

abbrev Candidates (κ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] :=
  {x : Obj P // Packed κ x}

def cert (κ : Cardinal.{0}) (v : α → Obj P) (φ : Existential α) :=
  ⨆ w : Candidates κ P, truth φ.check (add v w.val)

theorem cert_subst {v u : α → Obj P} (φ : Existential α)
    (a : (cert κ v φ).atCond p) (e : ∀ i, (v i =ᴮ u i).atCond p) :
    (cert κ u φ).atCond p := by
  rw [cert,some_at] at a ⊢
  intro q l
  obtain ⟨s,d,w,h⟩ := a q l
  refine ⟨s,d,w,truth_subst _ h ?_⟩
  rintro (_ | j)
  · exact eq_refl _ _
  · exact Value.down _ (d.trans l) (e j)

variable (v : α → Obj P)

theorem cert_eq_at (inf : ℵ₀ ≤ κ) (cap : CollectsAt κ P) (φ : Existential α) :
    existsIn v φ (fun x => x ∈ᴮ domain κ P) = cert κ v φ := by
  apply Value.ext
  intro p
  rw [existsIn,cert,some_at,some_at]
  constructor
  · intro h q l
    obtain ⟨r,k,x,m,u⟩ := h q l
    obtain ⟨s,d,y,b,e⟩ := small_local inf m r le_rfl
    refine ⟨s,d.trans k,⟨y,b⟩,truth_subst φ.check (Value.down _ d u) ?_⟩
    rintro (_|i)
    · exact e
    · exact eq_refl _ _
  · intro h q l
    obtain ⟨r,k,x,u⟩ := h q l
    exact ⟨r,k,x.val,x.property.in_domain_at inf cap le_rfl r,u⟩

theorem cert_eq (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (φ : Existential α) :
    existsIn v φ (fun x => x ∈ᴮ domain κ P) = cert κ v φ :=
  cert_eq_at v inf (cap.here inf) φ

theorem cert_fromBounded (inf : ℵ₀ ≤ κ) (f : Language.Matrix α) :
    cert κ v (.fromBounded f) = truth f v := by
  simp only [cert,Existential.fromBounded,truth_rename,
    show ∀ x : Obj P, add v x ∘ some = v from fun _ => rfl]
  let _ : Nonempty (Candidates κ P) :=
    ⟨⟨_,Packed.ground_packed inf 0 (by simp)⟩⟩
  rw [iSup_const]

theorem cert_rename (f : β → α) (φ : Existential β) :
    cert κ v (φ.rename f) = cert κ (v ∘ f) φ := by
  have eq (w : Obj P) : add v w ∘ Option.map f = add (v ∘ f) w := by
    funext i
    cases i <;> rfl
  simp only [cert,Existential.rename,truth_rename,eq]

theorem cert_or (φ ψ : Existential α) :
    cert κ v (φ.or ψ) = cert κ v φ ⊔ cert κ v ψ := by
  simp only [cert,Existential.or,truth_or,iSup_sup_eq]

theorem truth_inside (φ : Existential α) (w : Obj P) :
    truth φ.inside (add v w) =
      ⨆ x : Obj P, x ∈ᴮ w ⊓ truth φ.check (add v x) := by
  have eq (x : Obj P) : add (add v w) x ∘ Existential.skip = add v x := by
    funext i
    cases i <;> rfl
  simp only [Existential.inside,truth_exists,truth_rename,eq,Language.Matrix.add_none]

theorem truth_request (φ : Existential (Option α)) (w x : Obj P) :
    truth φ.request (add (add v w) x) =
      truth φ.inside (add (add v x) w) := by
  have eq (z : Obj P) : add (add (add v w) x) z ∘ Existential.skipTwo = add (add v x) z := by
    funext i
    rcases i with _|(_|a) <;> rfl
  simp only [Existential.request,truth_exists,truth_rename,eq,Language.Matrix.add_some,
    Language.Matrix.add_none,truth_inside]

theorem Packed.child {w : Obj P} (a : Packed κ w) (i : w.type) : Packed κ (w.func i) := by
  obtain ⟨I,sz,g,cl,j,rfl⟩ := a
  exact ⟨I,sz,g,cl,cl j i⟩

theorem inside_le (φ : Existential α) (w : Candidates κ P) :
    truth φ.inside (add v w.val) ≤ cert κ v φ := by
  rw [truth_inside]
  apply iSup_le
  intro x p h
  rw [cert,some_at]
  intro q l
  obtain ⟨s,d,j,_,e⟩ := (raw_member ..).mp h.1 q l
  refine ⟨s,d,⟨_,w.property.child j⟩,truth_subst _ (Value.down _ (d.trans l) h.2) ?_⟩
  rintro (_|i)
  · exact e
  · exact eq_refl _ _

theorem inside_of (φ : Existential α) {x w : Obj P}
    (m : (x ∈ᴮ w).atCond p) (h : (truth φ.check (add v x)).atCond p) :
    (truth φ.inside (add v w)).atCond p := by
  rw [truth_inside,← le_cone]
  exact le_iSup_of_le x (le_cone.mpr ⟨m,h⟩)

theorem mem_duo (x y : Obj P) (p : P) :
    (x ∈ᴮ ({x,y} : Obj P)).atCond p ∧ (y ∈ᴮ ({x,y} : Obj P)).atCond p := by
  rw [mem_two,mem_two,bv_eq_refl,bv_eq_refl,top_sup_eq,sup_top_eq]
  exact ⟨trivial,trivial⟩

theorem cert_and (inf : ℵ₀ ≤ κ) (φ ψ : Existential α) :
    cert κ v (φ.and ψ) = cert κ v φ ⊓ cert κ v ψ := by
  apply le_antisymm
  · apply iSup_le
    intro w
    rw [Existential.and,truth]
    exact inf_le_inf (inside_le _ _ _) (inside_le _ _ _)
  · intro p h
    rw [cert,some_at]
    intro q l
    obtain ⟨r,k,x,a⟩ := (some_at ..).mp h.1 q l
    obtain ⟨s,d,y,b⟩ := (some_at ..).mp h.2 r (k.trans l)
    have m := mem_duo x.val y.val s
    refine ⟨s,d.trans k,⟨_,Packed.two inf x.property y.property⟩,?_⟩
    rw [Existential.and,truth]
    exact ⟨inside_of _ _ m.1 (Value.down _ d a),inside_of _ _ m.2 b⟩

theorem cert_ex (inf : ℵ₀ ≤ κ) (φ : Existential (Option α)) :
    cert κ v (.ex φ) = ⨆ x : Candidates κ P, cert κ (add v x.val) φ := by
  apply le_antisymm
  · apply iSup_le
    intro w
    rw [Existential.ex,truth_exists]
    apply iSup_le
    intro x p h
    rw [some_at]
    intro q l
    obtain ⟨s,d,j,_,e⟩ := (raw_member ..).mp h.1 q l
    have a := h.2
    rw [truth_request] at a
    refine ⟨s,d,⟨_,w.property.child j⟩,cert_subst _ (Value.down _ (d.trans l)
      (inside_le _ _ w p a)) ?_⟩
    rintro (_|i)
    · exact e
    · exact eq_refl _ _
  · apply iSup_le
    intro x
    apply iSup_le
    intro y
    apply le_iSup_of_le (⟨_,Packed.two inf x.property y.property⟩ : Candidates κ P)
    rw [Existential.ex,truth_exists]
    apply le_iSup_of_le x.val
    intro p h
    have m := mem_duo x.val y.val p
    rw [truth_request]
    exact ⟨m.1,inside_of _ _ m.2 h⟩

/-- A single bag contains enough witnesses for all the inputs.
For a fixed input take an antichain of conditions carrying individual
certificates. Its witnesses work densely below every successful condition. -/
theorem collect_cert (inf : ℵ₀ ≤ κ) (cap : AntichainBound κ P) {I : Type}
    (sz : #I ≤ κ) (e : I → α → Obj P) (φ : Existential α) :
    ∃ w : Candidates κ P, ∀ i,
      cert κ (e i) φ ≤ truth φ.inside (add (e i) w.val) := by
  let S (i : I) : Set P := {q | ∃ w : Candidates κ P, (truth φ.check (add (e i) w.val)).atCond q}
  choose t sub anti maximal using fun i => antichain (S i)
  let B := Σ i, ↥(t i)
  have size : #B ≤ κ := by
    rw [mk_sigma]
    apply (sum_le_mk_mul_iSup _).trans
    apply (mul_le_mul' sz _).trans_eq (mul_eq_self inf)
    exact ciSup_le' fun i => cap _ (anti i)
  choose y good using fun j : B => show ∃ w : Candidates κ P,
    (truth φ.check (add (e j.1) w.val)).atCond j.2.val from sub _ j.2.property
  let g := fun j => (y j).val
  refine ⟨⟨_,Packed.of_family inf g size (fun j => (y j).property)⟩,?_⟩
  intro i p a
  apply Value.regular
  intro q l
  obtain ⟨r,k,x,h⟩ := (some_at ..).mp a q l
  obtain ⟨s,m,u,d,b⟩ := maximal i r ⟨x,h⟩
  let j : B := ⟨i,s,m⟩
  exact ⟨u,d.trans k,inside_of _ _ (family_entry g j u) (Value.down _ b (good j))⟩

/-- Collect after restricting the cone. The packed bag can depend on
this restriction, even when all the inputs have been fixed. -/
theorem local_cert_at (inf : ℵ₀ ≤ κ) (cap : CollectsAt κ P) {I : Type}
    (sz : #I ≤ κ) (e : I → α → Obj P) (φ : Existential α) (p : P) :
    ∃ q ≤ p, ∃ w : Candidates κ P, ∀ i r, r ≤ q →
      (cert κ (e i) φ).atCond r → (truth φ.inside (add (e i) w.val)).atCond r := by
  let S (i : I) : Set P := {q | ∃ w : Candidates κ P, (truth φ.check (add (e i) w.val)).atCond q}
  obtain ⟨q,l,t,sub,size,pred⟩ := cap.select inf sz S p
  let B := Σ i, ↥(t i)
  choose y good using fun j : B => show ∃ w : Candidates κ P,
    (truth φ.check (add (e j.1) w.val)).atCond j.2.val from sub _ j.2.property
  let g := fun j => (y j).val
  refine ⟨q,l,⟨_,Packed.of_family inf g size (fun j => (y j).property)⟩,?_⟩
  intro i r m a
  apply Value.regular
  intro u d
  obtain ⟨v,k,x,h⟩ := (some_at ..).mp a u d
  obtain ⟨s,z,o,f,b⟩ := pred i v (k.trans (d.trans m)) ⟨x,h⟩
  let j : B := ⟨i,s,z⟩
  exact ⟨o,f.trans k,inside_of _ _ (family_entry g j o) (Value.down _ b (good j))⟩

theorem local_cert (inf : ℵ₀ ≤ κ) (cap : Collects κ P) {I : Type}
    (sz : #I ≤ κ) (e : I → α → Obj P) (φ : Existential α) (p : P) :
    ∃ q ≤ p, ∃ w : Candidates κ P, ∀ i r, r ≤ q →
      (cert κ (e i) φ).atCond r → (truth φ.inside (add (e i) w.val)).atCond r :=
  local_cert_at inf (cap.here inf) sz e φ p

theorem cert_all_at (inf : ℵ₀ ≤ κ) (cap : CollectsAt κ P) (a : α)
    (m : Packed κ (v a)) (φ : Existential (Option α)) :
    cert κ v (.all a φ) = ⨅ x : Obj P, x ∈ᴮ v a ⟹ cert κ (add v x) φ := by
  apply le_antisymm
  · apply iSup_le
    intro w
    rw [Existential.all,truth]
    apply le_iInf
    intro x
    apply iInf_le_of_le x
    rw [truth_request]
    intro p h
    exact (imp_at ..).mpr fun q l mem => inside_le _ _ w q ((imp_at ..).mp h q l mem)
  · obtain ⟨I,sz,g,cl,i,eq⟩ := m
    intro p h
    apply (some_at ..).mpr
    intro s l
    rw [← eq] at h
    obtain ⟨t,d,w,hw⟩ := local_cert_at inf cap sz (fun i => add v (g i)) φ s
    refine ⟨t,d,w,?_⟩
    rw [Existential.all,all_truth,Language.Matrix.add_some,← eq]
    apply (all_at ..).mpr
    intro j
    apply (imp_at ..).mpr
    intro q m b
    rw [truth_request]
    obtain ⟨k,e⟩ := cl i j
    have z := (imp_at ..).mp ((all_at ..).mp h ((g i).func j)) q
      (m.trans (d.trans l)) (entry_mem _ _ b)
    rw [← e] at z ⊢
    exact hw k q m z

theorem cert_all (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (a : α)
    (m : Packed κ (v a)) (φ : Existential (Option α)) :
    cert κ v (.all a φ) = ⨅ x : Obj P, x ∈ᴮ v a ⟹ cert κ (add v x) φ :=
  cert_all_at v inf (cap.here inf) a m φ

end Continuum.SmallName
end
