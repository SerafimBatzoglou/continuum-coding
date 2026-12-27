import OmegaAD.Preserve

/-! A Boolean function witnessing full size. The map is total and local on
all names. Its restriction to the family is onto every subset name, including
sets added by the iteration. -/
noncomputable section
namespace OmegaAD.Forcing
open Cardinal Set Continuum Value StationaryName Preparation
variable {P : Type} [Preorder P] {p : P} {A B C : Name P}

theorem Same.symm (h : Same A B p) : Same B A p := fun s l i => (h s l i).symm
theorem Same.trans (h : Same A B p) (k : Same B C p) : Same A C p :=
  fun s l i => (h s l i).trans (k s l i)
theorem Same.down (h : Same A B p) {q : P} (l : q ≤ p) : Same A B q :=
  fun s k => h s (k.trans l)
theorem Same.self (A : Name P) (p : P) : Same A A p := fun _ _ _ => Iff.rfl

theorem check_same {X Y : Bits} (h : Same (check P X) (check P Y) p) : X = Y :=
  Set.ext fun i => h p le_rfl i

def Full (F : Name P → Value P) : Prop :=
  ∃ H : Name P → Name P, (∀ A B, Equal A B ≤ Equal (H A) (H B)) ∧
    ∀ Y, ∃ X, F X = ⊤ ∧ H X = Y

def liftMap (c : Bits → Bits) (g : Bits → Name P) (X : Name P) : Name P :=
  fun i => ⨆ z, Equal X (check P (c z)) ⊓ g z i

theorem lift_mono {c : Bits → Bits} {g : Bits → Name P} (h : Same A B p) (i : I)
    (u : (liftMap c g A i).atCond p) : (liftMap c g B i).atCond p := by
  apply (some_at ..).mpr
  intro q l
  obtain ⟨s,k,z,e,m⟩ := (some_at ..).mp u q l
  exact ⟨s,k,z,eq_at.mpr ((h.down (k.trans l)).symm.trans (eq_at.mp e)),m⟩

theorem lift_local (c : Bits → Bits) (g : Bits → Name P) (A B : Name P) :
    Equal A B ≤ Equal (liftMap c g A) (liftMap c g B) := by
  intro p hp
  exact eq_at.mpr fun s l i => ⟨lift_mono ((eq_at.mp hp).down l) i,
    lift_mono ((eq_at.mp hp).down l).symm i⟩

theorem lift_apply {c : Bits → Bits} (inj : Function.Injective c) (g : Bits → Name P)
    (z : Bits) : liftMap c g (check P (c z)) = g z := by
  funext i
  apply Value.ext
  intro p
  constructor
  · intro h
    apply Value.regular
    intro r l
    obtain ⟨s,k,b,e,m⟩ := (some_at ..).mp h r l
    obtain rfl := inj (check_same (eq_at.mp e))
    exact ⟨s,k,m⟩
  · intro h
    exact (some_at ..).mpr fun q l =>
      ⟨q,le_rfl,z,eq_at.mpr (Same.self _ _),(g z i).down l h⟩

theorem full_of_ground {F : Name P → Value P} (size : #(Name P) ≤ Lambda)
    (c : Bits → Bits) (inj : Function.Injective c) (hit : ∀ b, F (check P (c b)) = ⊤) :
    Full F := by
  have sz : #Bits = Lambda := by
    rw [Bits,mk_set,show #I = ℵ₁ from mk_ord_toType _]
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (size.trans_eq sz.symm)
  let g := Function.extend j (id : Name P → Name P) (fun _ _ => ⊥)
  refine ⟨liftMap c g,lift_local _ _,fun Y => ⟨_,hit (j Y),?_⟩⟩
  rw [lift_apply inj]
  exact j.injective.extend_apply _ _ _

def ClubValue (A : Name P) : Value P :=
  (⨅ i, ⨆ j : Ici i, A j.val) ⊓
  ⨅ i, ((⨆ j : Iio i, A j.val) ⊓ (⨅ j, ⨅ _ : j < i, ⨆ k : Ioo j i, A k.val))ᶜ ⊔ A i

def Stat (A : Name P) : Value P :=
  ⨅ c : Name P, (ClubValue c)ᶜ ⊔ (⨆ i, A i ⊓ c i)

theorem club_at : (ClubValue A).atCond p ↔ ClubAt A p := by
  simp only [ClubValue,inf_at,all_at,imp_at,ClubAt]
  exact and_congr_right fun _ => ⟨fun h q l i ne a => h i q l ⟨ne,a⟩,
    fun h i q l w => h q l i w.1 w.2⟩

theorem stat_at : (Stat A).atCond p ↔ StationaryAt A p := by
  simp only [Stat,all_at,imp_at,club_at,StationaryAt]
  exact ⟨fun h q l c => h c q l,fun h c q l => h q l c⟩

def AllStat (F : Name P → Value P) : Value P := ⨅ A, (F A)ᶜ ⊔ Stat A

theorem allStat_top {F : Name P → Value P} (s : ∀ A p, (F A).atCond p → StationaryAt A p) :
    AllStat F = ⊤ := by
  apply Value.ext
  intro p
  exact iff_of_true ((all_at ..).mpr fun A => (imp_at ..).mpr
    fun q _ h => stat_at.mpr (s A q h)) trivial

theorem check_stat (h : Preserves P) {L : Layout} {z : Bits} {e : Table}
    (s : Stationary (L.Extra e z)) :
    Stat (check P (L.Build true e z)) = ⊤ := by
  apply Value.ext
  intro p
  refine iff_of_true (stat_at.mpr (h _ ?_ p)) trivial
  intro c hc
  obtain ⟨i,m,t⟩ := s c hc
  exact ⟨i,m,Or.inr ⟨rfl,t⟩⟩

end OmegaAD.Forcing
