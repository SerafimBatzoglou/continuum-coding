import SingularRecord
import Continuum.CardinalSteps
import Continuum.SequenceDecoder
import Continuum.BooleanNames
open scoped Flypitch bSet
namespace SingularProduct
open Continuum Preparation Batch Cardinal Value Set
/-! All uncountable regulars suffice, without any chain condition.
The cofinality convention is definitionally that of PaperII.Preservation.
The pushforward step abstracts the index argument in
ContinuumChoice.Preservation.no_cofinal for arbitrary targets. -/
variable {P I Y Z : Type} [Preorder P] {p : P} {κ : Cardinal.{0}} {α β : Ordinal.{0}}

theorem finiteValues {f : I → Y → Value P} (h : FunctionAt f p) (sm : #I < ℵ₀) :
    ∃ q ≤ p, ∀ i, ∃ y, (f i y).atCond q := by
  classical
  have step (s : Finset I) : ∃ q ≤ p, ∀ i ∈ s, ∃ y, (f i y).atCond q := by
    induction s using Finset.induction_on with
    | empty => exact ⟨p,le_rfl,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨q,l,d⟩ := ih
      obtain ⟨r,k,y,m⟩ := (some_at ..).mp (h.total a) q l
      refine ⟨r,k.trans l,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|mem
      · exact ⟨y,m⟩
      obtain ⟨z,v⟩ := d i mem
      exact ⟨z,Value.down _ k v⟩
  let _ := mk_lt_aleph0_iff.mp sm
  let _ := Fintype.ofFinite I
  obtain ⟨q,l,d⟩ := step Finset.univ
  exact ⟨q,l,fun i => d i (Finset.mem_univ i)⟩

noncomputable def push (f : I → Y → Value P) (a : Y → Z) (i : I) (j : Z) :=
  ⨆ y : {y // a y = j}, f i y.val

theorem push_le (f : I → Y → Value P) (a : Y → Z) (i : I) (y : Y) :
    f i y ≤ push f a i (a y) :=
  le_iSup (fun z : {z // a z = a y} => f i z.val) ⟨y,rfl⟩

theorem push_fn {f : I → Y → Value P} (h : FunctionAt f p) (a : Y → Z) :
    FunctionAt (push f a) p := by
  constructor
  · intro i
    exact (show (⨆ y, f i y) ≤ (⨆ z, push f a i z) from
      iSup_le fun y => (push_le f a i y).trans (le_iSup _ _)) p (h.total i)
  · intro q l i j k u v
    obtain ⟨r,d,x,hx⟩ := (some_at ..).mp u q le_rfl
    obtain ⟨t,b,y,hy⟩ := (some_at ..).mp v r d
    have eq := h.single t (b.trans (d.trans l)) i _ _ (Value.down _ b hx) hy
    exact x.property.symm.trans ((congrArg a eq).trans y.property)

def AllReg (P : Type) [Preorder P] := ∀ ρ, RegularHeight ρ → RegularIn ρ P

theorem keepsCard (h : AllReg P) (κ : Cardinal.{0}) : Preserved P κ := by
  intro α lt p f total single onto
  have small := (mk_toType α).trans_lt (lt_ord.mp lt)
  have fn : FunctionAt f p := ⟨total,single⟩
  rcases lt_or_ge (#α.ToType) ℵ₀ with fin|inf
  · obtain ⟨q,l,d⟩ := finiteValues fn fin
    choose a ha using d
    have sur : Function.Surjective a := by
      intro y
      obtain ⟨r,k,i,m⟩ := (some_at ..).mp (onto y) q l
      exact ⟨i,single r (k.trans l) _ _ _ (Value.down _ k (ha i)) m⟩
    exact small.not_ge ((mk_ord_toType _).ge.trans (mk_le_of_surjective sur))
  let ρ := Order.succ (#α.ToType)
  have l : #α.ToType < ρ := Order.lt_succ _
  have reg : RegularHeight ρ := ⟨isRegular_succ inf,inf.trans_lt l⟩
  have cap : #(Index ρ) ≤ #(Index κ) := by
    rw [mk_ord_toType,mk_ord_toType]
    exact Order.succ_le_iff.mpr small
  obtain ⟨e⟩ := (le_def _ _).mp cap
  let _ := Index.nonempty reg.unct.le
  let a := Function.invFun e
  have g := push_fn fn a
  apply h _ reg α (lt_ord.mpr ((mk_toType α).symm.trans_lt l)) p _ g.total g.single
  intro j
  obtain ⟨y,equ⟩ := Function.invFun_surjective e.injective j
  apply (some_at ..).mpr
  intro q k
  obtain ⟨r,d,i,m⟩ := (some_at ..).mp (onto y) q k
  exact ⟨r,d,i,(le_iSup (fun u : Ici j => push f a i u.val)
    ⟨a y,equ.ge⟩) r (push_le f a i y r m)⟩

def Unbounded {I : Type} (f : I → α.ToType → Value P) (p : P) : Prop :=
  ∀ x : α.ToType, ∀ q ≤ p, ∃ r ≤ q, ∃ i y, x ≤ y ∧ (f i y).atCond r

def KeepsCof (P : Type) [Preorder P] (α : Ordinal.{0}) : Prop :=
  Preserved P α.cof ∧
  (∃ f : Index α.cof → α.ToType → Value P, ∀ p, FunctionAt f p ∧ Unbounded f p) ∧
  ∀ β < α.cof.ord, ∀ (f : Ordinal.ToType β → α.ToType → Value P) p,
    FunctionAt f p → ¬ Unbounded f p

theorem strict {I : Type} (f : I → α.ToType) (sm : #I < α.cof) :
    ∃ x, ∀ i, f i < x := by
  have no : ¬ IsCofinal (range f) := fun c =>
    sm.not_ge ((Ordinal.cof_toType α).symm.le.trans ((Order.cof_le c).trans mk_range_le))
  unfold IsCofinal at no
  push Not at no
  obtain ⟨x,h⟩ := no
  exact ⟨x,fun i => h _ (mem_range_self _)⟩

theorem keepsCof (h : AllReg P) (α : Ordinal.{0}) : KeepsCof P α := by
  obtain ⟨s,hs,sz⟩ := Order.exists_cof_eq α.ToType
  obtain ⟨e⟩ : Nonempty (Index α.cof ≃ s) :=
    Cardinal.eq.mp ((mk_ord_toType _).trans ((Ordinal.cof_toType _).symm.trans sz.symm))
  have hit (y : α.ToType) : ∃ j, y ≤ (e j).val := by
    obtain ⟨z,hz,l⟩ := hs y
    exact ⟨e.symm ⟨z,hz⟩,by simpa using l⟩
  choose a ha using hit
  refine ⟨keepsCard h _,⟨fun i x => Value.const P (x = (e i).val),fun p =>
    ⟨⟨fun i => (some_at ..).mpr fun q _ => ⟨q,le_rfl,_,rfl⟩,
    fun _ _ _ _ _ hx hy => Eq.trans hx (Eq.symm hy)⟩,
    fun x q _ => ⟨q,le_rfl,a x,_,ha x,rfl⟩⟩⟩,?_⟩
  intro β lt f p fn co
  have sm := (mk_toType β).trans_lt (lt_ord.mp lt)
  rcases lt_or_ge (#β.ToType) ℵ₀ with fin|inf
  · obtain ⟨q,l,d⟩ := finiteValues fn fin
    choose b hb using d
    obtain ⟨x,k⟩ := strict b sm
    obtain ⟨r,m,i,y,le,t⟩ := co x q l
    obtain rfl := fn.single r (m.trans l) i _ y (Value.down _ m (hb i)) t
    exact (k i).not_ge le
  have reg : RegularHeight α.cof :=
    ⟨⟨inf.trans sm.le,(Ordinal.cof_ord_cof _).ge⟩,inf.trans_lt sm⟩
  have g := push_fn fn a
  apply h _ reg β lt p _ g.total g.single
  intro j
  obtain ⟨x,hx⟩ := strict (fun k : Iio j => (e k.val).val) (Index.small j)
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,k,i,y,xy,m⟩ := co x q l
  have fit : j ≤ a y := le_of_not_gt fun bad =>
    (hx ⟨a y,bad⟩).not_ge (xy.trans (ha y))
  exact ⟨r,k,i,(le_iSup (fun u : Ici j => push f a i u.val) ⟨a y,fit⟩) r
    (push_le f a i y r m)⟩

def ExactPreservation (P : Type) [Preorder P] :=
  (∀ κ, Preserved P κ) ∧ (∀ α, KeepsCof P α)

def Model (P : Type) [Preorder P] :=
  ∃ _inst : Nonempty P, (⊥ : Value P) < ⊤ ∧
  Fol.all_forced_in ⊤ (_root_.V (Value P)) ZFC ∧ ExactPreservation P

theorem exactModel {T : Trees} (pr : Properties T) : Model (Visible T) := by
  let _ := pr.1
  exact ⟨pr.1,bot_lt_top,SmallName.models _,keepsCard pr.2.2.1,keepsCof pr.2.2.1⟩

theorem forestModel (h : Arithmetic) (atK : 2^Singular.K = Order.succ Singular.K)
    (src : FreeInput) :
    ∃ T : Trees, Forest T ∧ (∀ n i, (T n i).Normal) ∧
      Properties T ∧ Model (Visible T) := by
  obtain ⟨T,g,norm,pr⟩ := forcing h atK src
  exact ⟨T,g,norm,pr,exactModel pr⟩

end SingularProduct
