import Continuum.CutComparison

/-! # New enumeration names and the ground column function on a club -/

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

def enumeration (b : Table.Address ρ) (F : Obj P) :=
  bij (ground P ρ.ord) (pointAt P b.val) F

def sends (e : Table.Enum b) (F : Obj P) (u v : Continuum.Index ρ) (q : P) :=
  Maps (ground P ρ.ord) (pointAt P b.val) F (pointAt P u) (pointAt P (e v).val) q

def stable (e : Table.Enum b) (F : Obj P) (p : P) (i : Continuum.Index ρ) :=
  ∀ q ≤ p, ∀ u v, sends e F u v q → (u < i ↔ v < i)

theorem stable_club (reg : RegularHeight ρ) (ccc : CCC P) (e : Table.Enum b)
    (h : (enumeration b F).atCond p) :
    ∃ C : Set (Continuum.Index ρ), IsClub C ∧ ∀ i ∈ C, stable e F p i := by
  let D := fun u v q => q ≤ p ∧ sends e F u v q
  have L : ∀ i x y r s, D x i r → D y i s → Compatible r s → x = y := by
    rintro i x y r s ⟨l,a⟩ ⟨_,b'⟩ ⟨t,d,k⟩
    exact slot_eq (injective h (d.trans l) (a.down d) (b'.down k))
  have R : ∀ i x y r s, D i x r → D i y s → Compatible r s → x = y := by
    rintro i x y r s ⟨l,a⟩ ⟨_,b'⟩ ⟨t,d,k⟩
    exact e.injective (Subtype.ext (slot_eq
      (Compiled.single h (d.trans l) (a.down d) (b'.down k))))
  obtain ⟨C,g,d⟩ := agreement_club reg ccc D L R
  exact ⟨C,g,fun i a q l u v w => d i a u v q ⟨l,w⟩⟩

theorem sends_from (e : Table.Enum b) (h : (enumeration b F).atCond p) (l : q ≤ p)
    (x : Continuum.Index ρ) : ∃ r ≤ q, ∃ y, sends e F x y r := by
  obtain ⟨u,d,t,m⟩ := from_source h l (point_in x q)
  obtain ⟨r,k,y,v⟩ := point_cut m.tgt u le_rfl
  obtain ⟨y,rfl⟩ := e.surjective y
  exact ⟨r,k.trans d,y,(m.down k).replace v⟩

theorem sends_onto (e : Table.Enum b) (h : (enumeration b F).atCond p) (l : q ≤ p)
    (y : Continuum.Index ρ) : ∃ r ≤ q, ∃ x, sends e F x y r := by
  obtain ⟨u,d,t,m⟩ := onto h l ((point_lt _ _ _).mpr (e y).property)
  have a := m.src
  rw [ground_eq,family_mem] at a
  obtain ⟨r,k,x,v⟩ := a u le_rfl
  exact ⟨r,k.trans d,x,source_replace (m.down k) v⟩

def columnGraph (b : Table.Address ρ) (F : Obj P) (i j : Continuum.Index ρ) (G : Obj P) :=
  isoGraph (imageLt (pointAt P b.val) F) (pointAt P i) (pointAt P j) G

def related (e : Table.Enum b) (F G : Obj P) (q : P) (a : Iio i) (u : Iio j) :=
  ∃ x : Iio i, sends e F x.val a.val q ∧
    Maps (pointAt P i) (pointAt P j) G (pointAt P x.val) (pointAt P u.val) q

variable {e : Table.Enum b} {r : P}
theorem relation_total (h : (enumeration b F).atCond p)
    (g : (columnGraph b F i j G).atCond p) (s : stable e F p i)
    (x : Iio i) (q : P) (l : q ≤ p) :
    ∃ r ≤ q, ∃ y : Iio j, related e F G r x y := by
  obtain ⟨a,d,u,f⟩ := sends_onto e h l x.val
  have u' := (s a (d.trans l) _ _ f).mpr x.property
  obtain ⟨v,k,z,m⟩ := from_source g.1 (d.trans l) ((point_lt u i a).mpr u')
  obtain ⟨r,t,y,w⟩ := point_cut m.tgt v le_rfl
  exact ⟨r,t.trans (k.trans d),y,⟨u,u'⟩,f.down (t.trans k),(m.down t).replace w⟩

theorem relation_onto (h : (enumeration b F).atCond p)
    (g : (columnGraph b F i j G).atCond p) (s : stable e F p i)
    (y : Iio j) (q : P) (l : q ≤ p) :
    ∃ r ≤ q, ∃ x : Iio i, related e F G r x y := by
  obtain ⟨v,k,z,m⟩ := onto g.1 l ((point_lt y.val j q).mpr y.property)
  obtain ⟨a,d,u,w⟩ := point_cut m.src v le_rfl
  obtain ⟨r,t,x,f⟩ := sends_from e h (d.trans (k.trans l)) u.val
  exact ⟨r,t.trans (d.trans k),⟨x,(s r (t.trans (d.trans (k.trans l))) _ _ f).mp u.property⟩,
    u,f,(source_replace (m.down d) w).down t⟩

theorem relation_lt (h : (enumeration b F).atCond p)
    (g : (columnGraph b F i j G).atCond p) (k : r ≤ q) (l : q ≤ p)
    {x y : Iio i} {u v : Iio j} (a : related e F G r x u) (d : related e F G q y v) :
    (e x.val).val < (e y.val).val ↔ u < v := by
  obtain ⟨_,w,w'⟩ := a
  obtain ⟨_,t,t'⟩ := d
  exact (((point_lt _ _ r).symm.trans (compare_images h (k.trans l) w (t.down k)).symm).trans
    (image_iff g (k.trans l) w' (t'.down k)).symm).trans (point_lt _ _ r)

theorem column_eq (h : (enumeration b F).atCond p) (g : (columnGraph b F i j G).atCond p)
    (s : stable e F p i) : j = Table.column e i := by
  obtain ⟨f,a⟩ := (Columns.column_iff e i (Table.column e i)).mp rfl
  apply le_antisymm
  · apply cut_le p _ _ (fun r y x => related e F G r (f.symm x) y)
    · intro y q l
      obtain ⟨r,d,x,u⟩ := relation_onto h g s y q l
      exact ⟨r,d,f x,by rwa [f.symm_apply_apply]⟩
    · intro q r k l x y u v b d lt
      simpa only [f.apply_symm_apply] using
        (a (f.symm u) (f.symm v)).mp ((relation_lt h g k l b d).mpr lt)
  · apply cut_le p _ _ (fun r x y => related e F G r (f.symm x) y)
    · exact fun x => relation_total h g s (f.symm x)
    · intro q r k l x y u v b d lt
      apply (relation_lt h g k l b d).mp
      exact (a _ _).mpr (by simpa only [f.apply_symm_apply] using lt)

end Continuum.FiniteHeight.Values
end
