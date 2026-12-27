import SingularValueTotal
import Continuum.IdealValues
/-! Generalize the first-occurrence proof of Paper I from finite levels
to arbitrary ordinal indices. In particular m = ω need not be regular. -/
noncomputable abbrev Continuum.FiniteHeight.Transfinite.Positions (m : Ordinal.{0}) :=
  Continuum.Index (Cardinal.aleph (m+1))

/- Adapted from Continuum/Occurrence.lean. -/
/-! # First occurrences of new objects in a Boolean enumeration -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}


/-- Rows may repeat. Separation is required only within a row.
The witnesses to the size lower bound are names distinct on the cone. -/
structure ListAt (p : P) (D : Obj P → Value P) (G : Positions m → Obj P → Value P) : Prop where
  ext : ∀ i x y q, q ≤ p → (G i x).atCond q → (x =ᴮ y).atCond q → (G i y).atCond q
  single : ∀ i x y q, q ≤ p → (G i x).atCond q → (G i y).atCond q → (x =ᴮ y).atCond q
  valid : ∀ i x q, q ≤ p → (G i x).atCond q → (D x).atCond q
  supply : ∀ i, (⨆ x, G i x).atCond p
  onto : ∀ x q, q ≤ p → (D x).atCond q → (⨆ i, G i x).atCond q
  large : ∃ f : Positions m → Obj P, (∀ i, (D (f i)).atCond p) ∧
    ∀ i j q, q ≤ p → (f i =ᴮ f j).atCond q → i = j

namespace ListAt

def initial (G : Positions m → Obj P → Value P) (i : Positions m) (x : Obj P) :=
  ⨆ j : Set.Iio i, G j.val x

def first (G : Positions m → Obj P → Value P) (i : Positions m) (x : Obj P) :=
  G i x ⊓ (initial G i x)ᶜ

def earlier (G : Positions m → Obj P → Value P) (x y : Obj P) :=
  ⨆ i, initial G i x ⊓ first G i y

omit [Nonempty P] in
theorem starts (f : Positions m → Value P) (h : (⨆ i, f i).atCond p) :
    dense p fun q => ∃ i, (f i).atCond q ∧ ∀ j < i, (f j)ᶜ.atCond q := by
  intro q l
  let S := {i | ∃ r ≤ q, (f i).atCond r}
  have ne : S.Nonempty := by
    obtain ⟨r,k,i,b⟩ := (some_at ..).mp h q l
    exact ⟨i,r,k,b⟩
  let w := wellFounded_lt (α := Positions m)
  obtain ⟨r,k,b⟩ := show w.min S ne ∈ S from w.min_mem S ne
  exact ⟨r,k,_,b,fun j lt s d g => w.not_lt_min S (x := j) ⟨s,d.trans k,g⟩ lt⟩

theorem initial_at :
    (initial G i x).atCond p ↔ dense p fun q => ∃ j < i, (G j x).atCond q := by
  simp only [initial,some_at,dense,Subtype.exists,Set.mem_Iio,exists_prop]

theorem first_at : (first G i x).atCond p ↔
    (G i x).atCond p ∧ ∀ j < i, (G j x)ᶜ.atCond p := by
  constructor
  · exact fun a => ⟨a.1,fun j b q l v => a.2 q l (pick_at (⟨j,b⟩ : Set.Iio i) v)⟩
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro q l v
    obtain ⟨r,k,j,c,w⟩ := initial_at.mp v q le_rfl
    exact b j c r (k.trans l) w

variable (a : ListAt p D G)
include a

theorem first_total (l : q ≤ p) (h : (D x).atCond q) : (⨆ i, first G i x).atCond q := by
  apply (some_at ..).mpr
  intro r d
  obtain ⟨s,k,i,m⟩ := starts _ (a.onto x q l h) r d
  exact ⟨s,k,i,first_at.mpr m⟩

theorem first_index (l : q ≤ p) (e : (x =ᴮ y).atCond q)
    (h : (first G i x).atCond q) (k : (first G j y).atCond q) : i = j := by
  rcases lt_trichotomy i j with b|b|b
  · exact ((first_at.mp k).2 _ b q le_rfl (a.ext _ _ _ _ l h.1 e)).elim
  · exact b
  · exact ((first_at.mp h).2 _ b q le_rfl (a.ext _ _ _ _ l k.1 (eq_flip e))).elim

omit a in
theorem initial_iff (h : (first G i x).atCond q) :
    (initial G j x).atCond q ↔ i < j := by
  constructor
  · intro t
    obtain ⟨r,d,k,b,w⟩ := initial_at.mp t q le_rfl
    exact lt_of_le_of_lt (le_of_not_gt fun g => (first_at.mp h).2 k g r d w) b
  · exact fun lt => pick_at (⟨i,lt⟩ : Set.Iio j) h.1

theorem earlier_iff (l : q ≤ p) (h : (first G i x).atCond q) (k : (first G j y).atCond q) :
    (earlier G x y).atCond q ↔ i < j := by
  constructor
  · intro v
    obtain ⟨r,d,t,b,w⟩ := (some_at ..).mp v q le_rfl
    have e := a.first_index (d.trans l) (eq_refl _ _) w (Value.down _ d k)
    subst t
    exact (initial_iff (Value.down _ d h)).mp b
  · exact fun lt => pick_at j ⟨(initial_iff h).mpr lt,k⟩

end ListAt

end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/FirstOrderValues.lean. -/
/-! # Boolean well-order from a possibly redundant listing -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

namespace ListAt

theorem earlier_at :
    (earlier G x y).atCond p ↔
      dense p fun q => ∃ i j, i < j ∧ (first G i x).atCond q ∧ (first G j y).atCond q := by
  constructor
  · intro h q l
    obtain ⟨r,k,j,b,t⟩ := (some_at ..).mp h q l
    obtain ⟨s,d,i,lt,u⟩ := initial_at.mp b r le_rfl
    obtain ⟨v,e,a,m⟩ := starts (fun a => G a x) (pick_at i u) s le_rfl
    have f := first_at.mpr m
    exact ⟨v,e.trans (d.trans k),a,j,(initial_iff f).mp (Value.down _ (e.trans d) b),
      f,Value.down _ (e.trans d) t⟩
  · intro h
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,i,j,lt,a,b⟩ := h q l
    exact ⟨r,k,j,(initial_iff a).mpr lt,b⟩

def Least (G : Positions m → Obj P → Value P) (S : Obj P → Value P) (x : Obj P) :=
  S x ⊓ (⨆ y, S y ⊓ earlier G y x)ᶜ

variable (a : ListAt p D G)
include a

theorem typed (l : q ≤ p) (h : (earlier G x y).atCond q) : (D x ⊓ D y).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,j,_,u,v⟩ := earlier_at.mp h r d
  have t := k.trans (d.trans l)
  exact ⟨s,k,a.valid i x s t u.1,a.valid j y s t v.1⟩

theorem different (l : q ≤ p) (h : (earlier G x y).atCond q) : (x =ᴮ y)ᶜ.atCond q := by
  intro r d e
  obtain ⟨s,k,_,_,lt,u,v⟩ := earlier_at.mp h r d
  exact lt.ne (a.first_index (k.trans (d.trans l)) (Value.down _ k e) u v)

theorem transitive (l : q ≤ p) (h : (earlier G x y).atCond q) (b : (earlier G y z).atCond q) :
    (earlier G x z).atCond q := by
  apply earlier_at.mpr
  intro r d
  obtain ⟨s,k,i,j,lt,u,v⟩ := earlier_at.mp h r d
  obtain ⟨t,o,j',w,m,x',y'⟩ := earlier_at.mp b s (k.trans d)
  have eq := a.first_index (o.trans (k.trans (d.trans l))) (eq_refl _ _) (Value.down _ o v) x'
  subst j'
  exact ⟨t,o.trans k,i,w,lt.trans m,Value.down _ o u,y'⟩

theorem total (l : q ≤ p) (h : (D x).atCond q) (b : (D y).atCond q) :
    (earlier G x y ⊔ (x =ᴮ y ⊔ earlier G y x)).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,u⟩ := (some_at ..).mp (a.first_total l h) r d
  obtain ⟨t,o,j,v⟩ := (some_at ..).mp (a.first_total l b) s (k.trans d)
  have w := o.trans (k.trans (d.trans l))
  have f := Value.down _ o u
  refine ⟨t,o.trans k,?_⟩
  rcases lt_trichotomy i j with lt|eq|lt
  · exact left_at ((a.earlier_iff w f v).mpr lt)
  · subst j
    exact right_at (left_at (a.single i _ _ _ w f.1 v.1))
  · exact right_at (right_at ((a.earlier_iff w v f).mpr lt))

/-- A nonempty subfamily can depend on the generic, and is tested
against all names. Choose the first index still possible below the cone. -/
theorem least (l : q ≤ p) (S : Obj P → Value P)
    (ne : (⨆ x, D x ⊓ S x).atCond q) :
    (⨆ x, D x ⊓ Least G S x).atCond q := by
  let f (i : Positions m) := ⨆ x, first G i x ⊓ S x
  have hit : (⨆ i, f i).atCond q := by
    apply (some_at ..).mpr
    intro r d
    obtain ⟨s,k,x,b,g⟩ := (some_at ..).mp ne r d
    obtain ⟨t,o,i,v⟩ := (some_at ..).mp (a.first_total (k.trans (d.trans l)) b) s le_rfl
    exact ⟨t,o.trans k,i,pick_at x ⟨v,Value.down _ o g⟩⟩
  apply (some_at ..).mpr
  intro r d
  obtain ⟨s,k,i,h,miss⟩ := starts _ hit r d
  obtain ⟨t,o,x,v,b⟩ := (some_at ..).mp h s le_rfl
  have tp := o.trans (k.trans (d.trans l))
  refine ⟨t,o.trans k,x,a.valid _ _ _ tp v.1,b,?_⟩
  intro w u z
  obtain ⟨y,e,c,g,m⟩ := (some_at ..).mp z w le_rfl
  obtain ⟨a',a₁,j,n,b₁,b₂,b₃⟩ := earlier_at.mp m y le_rfl
  have at' := a₁.trans (e.trans u)
  have eq := a.first_index (at'.trans tp) (eq_refl _ _) b₃ (Value.down _ at' v)
  subst n
  exact miss j b₁ _ (at'.trans o) (pick_at c ⟨b₂,Value.down _ a₁ g⟩)

end ListAt
end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/ProperSegments.lean. -/
/-! # Proper prefixes and least omitted objects on arbitrary cones -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

namespace ListAt

theorem short (i : Positions m) : #(Set.Iio i) ≤ aleph m := by
  rw [← Order.lt_succ_iff,succ_aleph]
  exact Continuum.Index.small i

variable (a : ListAt p D G)
include a

/-- Even a partial function on a short domain misses some object.
A local choice suffices, since the covering claim would persist. -/
theorem misses (cap : Collects (aleph m) P) {I : Type} (sm : #I ≤ aleph m)
    (f : I → Obj P → Value P)
    (unique : ∀ i x y q, q ≤ p → (f i x).atCond q → (f i y).atCond q → (x =ᴮ y).atCond q) :
    (⨆ x, D x ⊓ (⨆ i, f i x)ᶜ).atCond p := by
  obtain ⟨g,hg,inj⟩ := a.large
  apply (some_at ..).mpr
  intro q l
  let S (i : I) := {r : P | r ≤ q ∧ ∃ j, (f i (g j)).atCond r}
  obtain ⟨r,d,t,sub,size,pred⟩ := cap.select (aleph0_le_aleph _) sm S q
  let T := Σ i, ↥(t i)
  choose j hit using fun k : T => (sub k.1 k.2.property).2
  have no : ¬ Function.Surjective j := by
    intro h
    have b := (mk_le_of_surjective h).trans size
    rw [mk_ord_toType,← succ_aleph] at b
    exact (Order.lt_succ _).not_ge b
  unfold Function.Surjective at no
  push Not at no
  obtain ⟨k,o⟩ := no
  refine ⟨r,d,g k,Value.down _ (d.trans l) (hg k),?_⟩
  intro s e w
  obtain ⟨v,b,i,m⟩ := (some_at ..).mp w s le_rfl
  obtain ⟨u,n,z,y,x⟩ := pred i v (b.trans e) ⟨b.trans (e.trans d),k,m⟩
  let c : T := ⟨i,u,n⟩
  have zp := y.trans (b.trans (e.trans (d.trans l)))
  exact o c (inj _ _ _ zp (unique _ _ _ _ zp (Value.down _ x (hit c)) (Value.down _ y m)))

theorem proper (cap : Collects (aleph m) P) (i : Positions m) :
    (⨆ y, D y ⊓ Least G (fun x => (initial G i x)ᶜ) y).atCond p :=
  a.least le_rfl _ (a.misses cap (short i) (fun j => G j.val)
    (fun j => a.single j.val))

theorem initial_typed (l : q ≤ p) (h : (initial G i x).atCond q) : (D x).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,j,_,m⟩ := initial_at.mp h r d
  exact ⟨s,k,a.valid j x s (k.trans (d.trans l)) m⟩

theorem cut (l : q ≤ p) (h : (D y).atCond q)
    (k : (Least G (fun x => (initial G i x)ᶜ) y).atCond q) :
    (initial G i x).atCond q ↔ (earlier G x y).atCond q := by
  constructor
  · intro b
    apply Value.regular
    intro r d
    obtain ⟨s,u,j,f⟩ := (some_at ..).mp (a.first_total l h) r d
    have v := u.trans d
    have ge : i ≤ j := le_of_not_gt fun t => k.1 s v ((initial_iff f).mpr t)
    obtain ⟨w,e,c,t,m⟩ := initial_at.mp b s v
    exact ⟨w,e.trans u,pick_at j ⟨pick_at (⟨c,t.trans_le ge⟩ : Set.Iio j) m,Value.down _ e f⟩⟩
  · intro b
    apply Value.regular
    intro r d
    by_contra! bad
    exact k.2 r d (pick_at x ⟨fun _ e => bad _ e,Value.down _ d b⟩)

theorem endpoint (l : q ≤ p) (h : (first G i y).atCond q) :
    (initial G i x).atCond q ↔ (earlier G x y).atCond q := by
  refine ⟨fun b => pick_at i ⟨b,h⟩,?_⟩
  intro b
  apply Value.regular
  intro r d
  obtain ⟨s,k,j,m,t⟩ := (some_at ..).mp b r d
  have e := a.first_index (k.trans (d.trans l)) (eq_refl _ _) t (Value.down _ (k.trans d) h)
  subst j
  exact ⟨s,k,m⟩

end ListAt
end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/RankSelection.lean. -/
/-! # Selecting the least element outside all previous ranks -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

namespace ListAt

def clean (D : Obj P → Value P) (G : Positions m → Obj P → Value P) : Positions m → Obj P → Value P :=
  wellFounded_lt.fix (C := fun _ : Positions m => Obj P → Value P) fun i h =>
    Least G (fun x => D x ⊓ (⨆ j : Set.Iio i, h j.val j.property x)ᶜ)

def available (D : Obj P → Value P) (G : Positions m → Obj P → Value P) (i : Positions m) (x : Obj P) :=
  D x ⊓ (initial (clean D G) i x)ᶜ

theorem clean_eq : clean D G i = Least G (available D G i) :=
  WellFounded.fix_eq _ _ _

theorem clean_valid (h : (clean D G i x).atCond q) : (available D G i x).atCond q := by
  rw [clean_eq] at h
  exact h.1

theorem clean_earliest (h : (clean D G i x).atCond q) (b : (available D G i y).atCond q) :
    ¬ (earlier G y x).atCond q := by
  rw [clean_eq] at h
  exact fun e => h.2 q le_rfl (pick_at y ⟨b,e⟩)

theorem remains (l : i ≤ j) (h : (available D G j x).atCond q) :
    (available D G i x).atCond q := by
  refine ⟨h.1,fun r d w => ?_⟩
  obtain ⟨s,k,u,b,v⟩ := initial_at.mp w r le_rfl
  exact h.2 s (k.trans d) (pick_at (⟨u,b.trans_le l⟩ : Set.Iio j) v)

variable (a : ListAt p D G)
include a

theorem substitute (l : q ≤ p) (e : (x =ᴮ y).atCond q) (h : (D x).atCond q) :
    (D y).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,g⟩ := (some_at ..).mp (a.onto x q l h) r d
  have sp := k.trans (d.trans l)
  exact ⟨s,k,a.valid i y s sp (a.ext i x y s sp g (Value.down _ (k.trans d) e))⟩

theorem earlier_subst (l : q ≤ p) (e : (x =ᴮ y).atCond q)
    (h : (earlier G z x).atCond q) : (earlier G z y).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,b,f⟩ := (some_at ..).mp h r d
  have sp := k.trans (d.trans l)
  have eq := Value.down _ (k.trans d) e
  refine ⟨s,k,pick_at i ⟨b,a.ext i _ _ s sp f.1 eq,?_⟩⟩
  intro t v m
  obtain ⟨u,o,j,w,g⟩ := initial_at.mp m t le_rfl
  have us := o.trans v
  exact (first_at.mp f).2 _ w _ us (a.ext j _ _ _ (us.trans sp) g (eq_flip (Value.down _ us eq)))

theorem clean_ext (i : Positions m) (l : q ≤ p) (h : (clean D G i x).atCond q)
    (e : (x =ᴮ y).atCond q) : (clean D G i y).atCond q := by
  induction i using (wellFounded_lt (α := Positions m)).induction generalizing q x y with
  | h i ih =>
    rw [clean_eq] at h ⊢
    refine ⟨⟨a.substitute l e h.1.1,?_⟩,?_⟩
    · intro r d v
      obtain ⟨s,k,j,b,t⟩ := initial_at.mp v r le_rfl
      have w := k.trans d
      exact h.1.2 s w (pick_at (⟨j,b⟩ : Set.Iio i)
        (ih j b (w.trans l) t (eq_flip (Value.down _ w e))))
    · intro r d v
      obtain ⟨s,k,z,b,t⟩ := (some_at ..).mp v r le_rfl
      have w := k.trans d
      exact h.2 s w (pick_at z ⟨b,a.earlier_subst (w.trans l) (eq_flip (Value.down _ w e)) t⟩)

theorem clean_single (l : q ≤ p) (h : (clean D G i x).atCond q)
    (k : (clean D G i y).atCond q) : (x =ᴮ y).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,v,h'|h'⟩ := a.total l (clean_valid h).1 (clean_valid k).1 r d
  · have u := v.trans d
    exact (clean_earliest (Value.down _ u k) (Value.down _ u (clean_valid h)) h').elim
  obtain ⟨t,b,e|e⟩ := h' s le_rfl
  · exact ⟨t,b.trans v,e⟩
  have u := b.trans (v.trans d)
  exact (clean_earliest (Value.down _ u h) (Value.down _ u (clean_valid k)) e).elim

theorem clean_total (cap : Collects (aleph m) P) (i : Positions m) :
    (⨆ x, clean D G i x).atCond p := by
  have ne := a.misses cap (short i) (fun j => clean D G j.val)
    (fun _ _ _ _ l => a.clean_single l)
  have b := a.least le_rfl (available D G i)
    (show (⨆ x, D x ⊓ available D G i x).atCond p from by
      simp only [available,← inf_assoc,inf_idem]
      exact ne)
  rw [clean_eq]
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,d,x,_,t⟩ := (some_at ..).mp b q l
  exact ⟨r,d,x,t⟩

end ListAt
end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/RankValues.lean. -/
/-! # The order type of the listing after discarding repeats -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

namespace ListAt

variable (a : ListAt p D G)
include a

theorem early_enough (cap : Collects (aleph m) P) (i : Positions m) (l : q ≤ p)
    (f : (first G i x).atCond q) :
    (⨆ j : Set.Iic i, clean D G j.val x).atCond q := by
  induction i using (wellFounded_lt (α := Positions m)).induction generalizing q x with
  | h i ih =>
    apply Value.regular
    intro r d
    by_contra! none
    have av : (available D G i x).atCond r := by
      refine ⟨a.valid i _ r (d.trans l) (Value.down _ d f.1),?_⟩
      intro s e v
      obtain ⟨t,k,j,b,w⟩ := initial_at.mp v s le_rfl
      exact none t (k.trans e) (pick_at (⟨j,b.le⟩ : Set.Iic i) w)
    obtain ⟨s,e,y,t⟩ := (some_at ..).mp (a.clean_total cap i) r (d.trans l)
    have sp := e.trans (d.trans l)
    have A := clean_valid t
    obtain ⟨u,k,j,g⟩ := (some_at ..).mp (a.first_total sp A.1) s le_rfl
    have up := k.trans sp
    have b := Value.down _ (k.trans (e.trans d)) f
    rcases lt_trichotomy j i with lt|eq|lt
    · obtain ⟨v,o,c,w⟩ := (some_at ..).mp (ih j lt up g) u le_rfl
      exact A.2 v (o.trans k) (pick_at (⟨c.val,c.property.trans_lt lt⟩ : Set.Iio i) w)
    · subst j
      have eq := a.single i y x u up g.1 b.1
      exact none u (k.trans e) (pick_at (⟨i,Set.mem_Iic.mpr le_rfl⟩ : Set.Iic i)
        (a.clean_ext i up (Value.down _ k t) eq))
    · exact clean_earliest (Value.down _ k t) (Value.down _ (k.trans e) av)
        ((a.earlier_iff up b g).mpr lt)

theorem clean_onto (cap : Collects (aleph m) P) (l : q ≤ p) (h : (D x).atCond q) :
    (⨆ i, clean D G i x).atCond q := by
  apply (some_at ..).mpr
  intro r d
  obtain ⟨s,k,i,b⟩ := (some_at ..).mp (a.first_total l h) r d
  obtain ⟨t,e,j,v⟩ := (some_at ..).mp (a.early_enough cap i (k.trans (d.trans l)) b) s le_rfl
  exact ⟨t,e.trans k,j.val,v⟩

theorem clean_lt (l : q ≤ p) (h : (clean D G i x).atCond q) (k : (clean D G j y).atCond q)
    (lt : i < j) : (earlier G x y).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,e,w|w⟩ := a.total l (clean_valid h).1 (clean_valid k).1 r d
  · exact ⟨s,e,w⟩
  obtain ⟨t,u,b|b⟩ := w s le_rfl
  · have v := u.trans (e.trans d)
    exact ((clean_valid k).2 t v (pick_at (⟨i,lt⟩ : Set.Iio j)
      (a.clean_ext i (v.trans l) (Value.down _ v h) b))).elim
  have v := u.trans (e.trans d)
  exact (clean_earliest (Value.down _ v h) (remains lt.le (Value.down _ v (clean_valid k))) b).elim

theorem clean_order (l : q ≤ p) (h : (clean D G i x).atCond q) (k : (clean D G j y).atCond q) :
    (earlier G x y).atCond q ↔ i < j := by
  refine ⟨fun b => ?_,a.clean_lt l h k⟩
  rcases lt_trichotomy i j with lt|eq|lt
  · exact lt
  · subst j
    exact (a.different l b q le_rfl (a.clean_single l h k)).elim
  · exact (a.different l (a.transitive l b (a.clean_lt l k h lt)) q le_rfl (eq_refl _ _)).elim

/-- A total Boolean bijection on the full initial ordinal, with the
indexed order agreeing with the proper-segment order on every cone. -/
theorem order_type (cap : Collects (aleph m) P) :
    ∃ B : Positions m → Obj P → Value P, ListAt p D B ∧
      ∀ i j x y q, q ≤ p → (B i x).atCond q → (B j y).atCond q →
        ((x =ᴮ y).atCond q ↔ i = j) ∧ ((earlier G x y).atCond q ↔ i < j) := by
  refine ⟨clean D G,⟨fun i _ _ _ l => a.clean_ext i l,
    fun _ _ _ _ l => a.clean_single l,fun _ _ _ _ h => (clean_valid h).1,
    a.clean_total cap,fun _ _ l => a.clean_onto cap l,a.large⟩,?_⟩
  intro i j x y q l h k
  refine ⟨⟨fun e => ?_,fun eq => by subst j; exact a.clean_single l h k⟩,a.clean_order l h k⟩
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (a.different l (a.clean_lt l h k lt) q le_rfl e).elim
  · exact eq
  · exact (a.different l (a.clean_lt l k h lt) q le_rfl (eq_flip e)).elim

end ListAt
end Continuum.FiniteHeight.Transfinite
end
