import Continuum.ClubValues
import Continuum.WitnessUnion

/-! # Comparing rows at arbitrary names with rows at ranked outputs -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α : Type} {p q : P} {m : ℕ}
open Iteration.Final Tower.Eval BooleanTest.Game
variable {n : ℕ} {F : Language.Matrix (Params (n+1))}
    {i x y d e w u c : Entry (n+1) P}

def rowValue (F : Language.Matrix (Params m)) (i x d w : Obj P) :=
  ordinalValue i ⊓ (x ⊆ᴮ topSet P m ⊓ ((d =ᴮ z P ⊔ singletonValue d) ⊓
    truth F (Template.args (levels P m) i x d w)))

theorem graph_truth (F : Language.Matrix (Params m)) (v : α → Obj P)
    (a : Fin (m+1) → α) (i x d w : α) (h : v ∘ a = levels P m) :
    truth (Template.graph F a i x d w) v = rowValue F (v i) (v x) (v d) (v w) := by
  have e : v ∘ Template.args a i x d w =
      Template.args (levels P m) (v i) (v x) (v d) (v w) := by
    funext j
    rcases j with j|(_|_|_|_)
    · exact congrFun h j
    all_goals rfl
  have t : v (a (Fin.last m)) = topSet P m := congrFun h (Fin.last m)
  simp only [Template.graph,Compiled.t_and,truth_ordinal,truth_sub,truth_or,empty_truth,
    unit_truth,truth_rename,e,t,rowValue]

def atRow (F : Language.Matrix (Params m)) (j : Index m) (Y : Points m → Value P)
    (d : Value P) (w : Entry m P) :=
  truth F (Template.args (levels P m) (atOrd P m j).val (write Y).val (bit (m := m) d).val w.val)

/-- The remaining formula-specific calculation involves just the matrix at
canonical ordinals and subset names, including nonconstant bits. -/
def Realizes (P : Type) [Preorder P] [Nonempty P] (F : Language.Matrix (Params (n+1))) :=
  ∀ j Y d, (⨆ w, atRow F j Y d w) = Tower.Eval.graph (n := n) P j Y d

variable {j : Index (n+1)} {Y : Points (n+1) → Value P} {b : Value P}

theorem canonical (rep : Realizes P F)
    (h : (rowValue F i.val x.val d.val w.val).atCond p)
    (ei : (i.val =ᴮ (atOrd P _ j).val).atCond p)
    (ex : (x.val =ᴮ (write Y).val).atCond p)
    (ed : (d.val =ᴮ (bit (m := n+1) b).val).atCond p) :
    (Tower.Eval.graph (n := n) P j Y b).atCond p := by
  rw [← rep j Y b]
  apply pick_at w
  apply truth_subst F h.2.2.2
  rintro (_|(_|_|_|_))
  · exact eq_refl _ _
  · exact ei
  · exact ex
  · exact ed
  · exact eq_refl _ _

theorem from_canonical (h : (atRow F j Y b w).atCond p)
    (ei : (i.val =ᴮ (atOrd P _ j).val).atCond p)
    (ex : (x.val =ᴮ (write Y).val).atCond p) :
    (rowValue F i.val x.val (bit (m := n+1) b).val w.val).atCond p := by
  refine ⟨(Internal.ordinal_iff ..).mpr (ord_eq_subst (eq_flip ei) (ground_ord _ _)),?_,?_,?_⟩
  · have a := write_sub Y p
    rw [subset_unfold',all_at] at a ⊢
    intro t
    apply (imp_at ..).mpr
    exact fun q l m => (imp_at ..).mp (a t) q l (mem_subst (eq_refl _ _) (Value.down _ l ex) m)
  · rw [bit_empty,bit_unit,sup_comm,sup_compl_eq_top]
    trivial
  · apply truth_subst F h
    rintro (_|(_|_|_|_))
    · exact eq_refl _ _
    · exact eq_flip ei
    · exact eq_flip ex
    · exact eq_refl _ _
    · exact eq_refl _ _

def subsetRead (x : Entry m P) := (Tower.Full.points P m).trace x.val

theorem unique (cap : Collects (base (n+1)) P) (rep : Realizes P F) (s : Preparation.NamedClauses n P)
    (g : (rowValue F i.val x.val d.val w.val).atCond p)
    (k : (rowValue F i.val y.val e.val u.val).atCond p) :
    (x.val =ᴮ y.val ⊓ d.val =ᴮ e.val).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,a,j,b⟩ := local_ord cap i g.1 q l
  have rp := a.trans l
  have X := local_set (Value.down _ rp g.2.1)
  have Y := local_set (Value.down _ rp k.2.1)
  have D := local_bit (m := n+1) (Value.down _ rp g.2.2.1)
  have E := local_bit (m := n+1) (Value.down _ rp k.2.2.1)
  have G := canonical (i := i) (x := x) (d := d) (w := w) rep (Value.down _ rp g) b X D
  have K := canonical (i := i) (x := y) (d := e) (w := u) rep (Value.down _ rp k) b Y E
  obtain ⟨eq,ee⟩ := s.unique _ _ _ _ _ r G K
  exact ⟨r,a,eq_trans (eq_trans X (set_ext eq)) (eq_flip Y),
    eq_trans (eq_trans D (bit_ext ee)) (eq_flip E)⟩

theorem positive (cap : Collects (base (n+1)) P) (rep : Realizes P F) (s : Preparation.NamedClauses n P)
    (g : (rowValue F i.val x.val d.val w.val).atCond p)
    (hd : (singletonValue d.val).atCond p)
    (hc : (clubValue (n+1) c.val).atCond p) :
    (hitValue x.val c.val).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,a,j,b⟩ := local_ord cap i g.1 q l
  have rp := a.trans l
  have X := local_set (Value.down _ rp g.2.1)
  have D := local_bit (m := n+1) g.2.2.1
  have h : (z P ∈ᴮ d.val).atCond p := by
    have W := unit_truth (fun _ : Unit => d.val) ()
    have V := unit_truth (fun _ : Unit => (bit (m := n+1) (z P ∈ᴮ d.val)).val) ()
    rw [bit_unit] at V
    rw [← V]
    exact truth_subst _ (v := fun _ => d.val) (W.symm ▸ hd) (fun _ => D)
  have eq := eq_trans D (bit_ext (e := ⊤) (fun t u => iff_of_true (Value.down _ u h) trivial))
  have G := canonical (i := i) (x := x) (d := d) (w := w) rep
    (Value.down _ rp g) b X (Value.down _ rp eq)
  exact ⟨r,a,meets_of_stationary X (s.positive _ _ r G) (Value.down _ rp hc)⟩

theorem negative (cap : Collects (base (n+1)) P) (rep : Realizes P F) (s : Preparation.NamedClauses n P)
    (g : (rowValue F i.val x.val d.val w.val).atCond p)
    (hd : (d.val =ᴮ z P).atCond p) :
    dense p fun q => ∃ a : Entry (n+1) P,
      (clubValue (n+1) a.val ⊓ (hitValue x.val a.val)ᶜ).atCond q := by
  intro q l
  obtain ⟨r,a,j,b⟩ := local_ord cap i g.1 q l
  have rp := a.trans l
  have X := local_set (Value.down _ rp g.2.1)
  have D : ((bit (m := n+1) (⊥ : Value P)).val =ᴮ z P).atCond p := by
    rw [bit_empty,compl_bot]
    trivial
  have G := canonical (i := i) (x := x) (d := d) (w := w) rep
    (Value.down _ rp g) b X (Value.down _ rp (eq_trans hd (eq_flip D)))
  obtain ⟨t,k,C,hC,miss⟩ := StationaryName.miss_club (s.negative _ _ r G r le_rfl)
  refine ⟨t,k.trans a,write C,(write_club _).mpr hC,?_⟩
  intro u e m
  have hit := (hit_iff (Value.down _ (e.trans k) X)).mp m
  rw [write,Coordinates.trace_write] at hit
  exact miss u e hit

theorem total_rows (cap : Collects (base (n+1)) P) (rep : Realizes P F) (s : Preparation.NamedClauses n P)
    (hi : (ordinalValue i.val).atCond p) :
    dense p fun q => ∃ x d w : Entry (n+1) P,
      (rowValue F i.val x.val d.val w.val).atCond q := by
  intro q l
  obtain ⟨r,a,j,b⟩ := local_ord cap i hi q l
  obtain ⟨Y,d,e⟩ := s.total j
  rw [← rep j Y d] at e
  obtain ⟨t,k,w,h⟩ := (some_at ..).mp (show (⨆ w, atRow F j Y d w).atCond r by
    rw [e]; trivial) r le_rfl
  exact ⟨t,k.trans a,write Y,bit d,w,from_canonical (i := i) (x := write Y)
    h (Value.down _ k b) (eq_refl _ _)⟩

theorem onto_rows (rep : Realizes P F) (s : Preparation.NamedClauses n P)
    (hx : (x.val ⊆ᴮ topSet P (n+1)).atCond p) :
    dense p fun q => ∃ i d w : Entry (n+1) P,
      (rowValue F i.val x.val d.val w.val).atCond q := by
  intro q l
  obtain ⟨j,d,e⟩ := s.onto (subsetRead x)
  rw [← rep j _ d] at e
  obtain ⟨t,k,w,h⟩ := (some_at ..).mp (show (⨆ w, atRow F j (subsetRead x) d w).atCond q by
    rw [e]; trivial) q le_rfl
  exact ⟨t,k,atOrd P _ j,bit d,w,from_canonical (i := atOrd P _ j) (x := x)
    h (eq_refl _ _) (local_set (Value.down _ (k.trans l) hx))⟩

end Continuum.FiniteHeight.Template.Boolean
end
