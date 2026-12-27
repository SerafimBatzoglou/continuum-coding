import OmegaAD.Markers

/-! Ordinary transfer, including partially enumerated prefixes. -/
noncomputable section
namespace OmegaAD
open Set Cardinal Continuum
namespace Layout
variable {L : Layout} {on : Bool} {A B z w : Bits} {e : Table}

theorem Test.cofinal (h : L.Test on e A) : IsCofinal A := by
  choose u hu using fun a => (h.total a).exists
  have hf : Function.Injective fun a => L.mark (a,u a) :=
    fun _ _ eq => congrArg Prod.fst (L.mark.injective eq)
  intro i
  obtain ⟨a,ha⟩ := longRange hf i
  exact ⟨_,hu a,ha⟩

theorem differs {x y : Bits} (h : x ≠ y) : ∃ i, ¬ (i ∈ x ↔ i ∈ y) := by
  by_contra! k
  exact h (Set.ext k)

theorem Test.separate (h : L.Test on e A) (k : L.Test on e B) (neq : L.read A ≠ L.read B) :
    ∃ b, ∀ x ∈ A ∩ B, x < b := by
  obtain ⟨d,hd⟩ := differs neq
  obtain ⟨d',ld⟩ := regular_mu.no_max.exists_gt d
  choose u hu using fun a => (h.total a).exists
  obtain ⟨b,hb⟩ := smallBound (Index.small d') fun a => L.mark (a.val,u a.val)
  refine ⟨max b d',?_⟩
  rintro x ⟨p,q⟩
  by_cases m : x ∈ range L.mark
  · obtain ⟨⟨a,i,t⟩,rfl⟩ := m
    have hi := (h.hit a i t p).2.join (k.hit a i t q).2
    have ad : a ≤ d := le_of_not_gt fun l => hd (hi d l)
    have eq : (i,t) = u a := (h.total a).unique p (hu a)
    change L.mark (a,(i,t)) < _
    rw [eq]
    exact (hb ⟨a,ad.trans_lt ld⟩).trans_le (le_max_left _ _)
  · have hi := ((h.off _ m).mp p).2.2.join ((k.off _ m).mp q).2.2
    have xd : x ≤ d := le_of_not_gt fun l => hd (hi d l)
    exact (xd.trans_lt ld).trans_le (le_max_right _ _)

theorem notMaximal (L : Layout) : ∃ U : Bits, IsCofinal U ∧
    ∀ A e on, L.Test on e A → ∃ b, ∀ x ∈ U ∩ A, x < b := by
  let _ := Index.nonempty (ρ := ℵ₁) aleph0_lt_aleph_one.le
  let d : I := Classical.arbitrary I
  let f : I → I := fun i => L.mark (d,i,true)
  have hf : Function.Injective f := fun _ _ e =>
    congrArg (fun v => v.2.1) (L.mark.injective e)
  refine ⟨range f,fun i => ?_,?_⟩
  · obtain ⟨a,ha⟩ := longRange hf i
    exact ⟨_,⟨_,rfl⟩,ha⟩
  · intro A e on h
    obtain ⟨u,hu,_⟩ := h.total d
    obtain ⟨b,hb⟩ := regular_mu.no_max.exists_gt (L.mark (d,u))
    refine ⟨b,?_⟩
    rintro x ⟨⟨i,rfl⟩,hi⟩
    have eq : (i,true) = u := (h.total d).unique hi hu
    change L.mark (d,(i,true)) < b
    rwa [eq]

end Layout

structure AlmostDisjoint (F : Set Bits) : Prop where
  large : ∀ A ∈ F, IsCofinal A
  bounded : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ b, ∀ x ∈ A ∩ B, x < b

structure Reader where
  valid : Bits → Prop
  decode : Bits → Table

def Reader.Correct (R : Reader) (e : Table) : Prop :=
  ∀ z, R.valid z → R.decode z = e

def family (L : Layout) (R : Reader) (on : Bool) : Set Bits :=
  {A | R.valid (L.read A) ∧ L.Test on (R.decode (L.read A)) A ∧
    (on = true → Stationary A)}

variable {L : Layout} {R : Reader} {on : Bool} {A z : Bits} {e : Table}

theorem family_test (c : R.Correct e) (h : A ∈ family L R on) : L.Test on e A :=
  c _ h.1 ▸ h.2.1

theorem family_ad (c : R.Correct e) (u : e.Single) : AlmostDisjoint (family L R on) := by
  refine ⟨fun _ h => (family_test c h).cofinal,?_⟩
  intro A h B k ne
  have p := family_test c h
  have q := family_test c k
  apply p.separate q
  intro eq
  exact ne ((p.reconstruct u).trans ((congrArg (L.Build on e) eq).trans (q.reconstruct u).symm))

theorem family_stationary (h : A ∈ family L R true) : Stationary A :=
  h.2.2 rfl

theorem family_member (c : R.Correct e) (u : e.Single) (v : R.valid z) (all : e.Covers z)
    (s : on = true → Stationary (L.Extra e z)) :
    L.Build on e z ∈ family L R on := by
  have r : L.read (L.Build on e z) = z := Layout.read_build all
  change R.valid _ ∧ L.Test _ _ _ ∧ _
  rw [r,c z v]
  refine ⟨v,Layout.build_test u all,?_⟩
  intro hon K hK
  obtain ⟨i,hi,hit⟩ := s hon K hK
  exact ⟨i,hi,Or.inr ⟨hon,hit⟩⟩

theorem family_size {D : Type} (sz : #D = 2 ^ ℵ₁) (c : R.Correct e) (u : e.Single)
    (f : D → Bits) (inj : Function.Injective f)
    (valid : ∀ b, R.valid (f b)) (all : ∀ b, e.Covers (f b))
    (s : ∀ b, on = true → Stationary (L.Extra e (f b))) :
    #(family L R on) = 2 ^ ℵ₁ := by
  let g : D → family L R on :=
    fun b => ⟨_,family_member c u (valid b) (all b) (s b)⟩
  have recover (b) : L.read (g b).val = f b := Layout.read_build (all b)
  have hi : Function.Injective g := by
    intro a b h
    apply inj
    rw [← recover a,← recover b,h]
  refine le_antisymm ((mk_set_le _).trans ?_) (sz.ge.trans (mk_le_of_injective hi))
  change #(Set I) ≤ _
  rw [mk_set, show #I = ℵ₁ from mk_ord_toType _]

end OmegaAD
