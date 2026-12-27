import SingularCoordinates
noncomputable section
open scoped Flypitch bSet
namespace Singular.BoolSet
open Continuum SmallName Internal Language Value Cardinal Godel SingularProduct Read
open Language.Matrix (add add_none add_some)
open SmallName.Compiled (t_and t_mem t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p : P}
  {Q : Queries} {T : Trees}

def laws (T : Trees) (A : Bits → Value P) : Value P :=
  let forbid := fun b x y z => (Value.const P (Reject T b (digit x) (digit y) (digit z)))ᶜ
  let good := ⨅ x, (A x)ᶜ ⊔ Value.const P (Allowed (digit x))
  let hit := ⨅ x, (Value.const P (Need (digit x)))ᶜ ⊔
    ⨆ y, A y ⊓ Value.const P (Answers (digit x) (digit y))
  let ok := ⨅ x, ⨅ y, (A y)ᶜ ⊔ ⨅ z, (A z)ᶜ ⊔
    (((A x)ᶜ ⊔ forbid true x y z) ⊓ ((A x)ᶜᶜ ⊔ forbid false x y z))
  good ⊓ (hit ⊓ ok)

theorem validValue (c : Catalogue Q T) (k m a : α) (v : α → Obj P)
    (A : Bits → Value P) (ek : v k = domain P) (em : v m = name P (site K))
    (ea : v a = write A) :
    truth (validM Q k m a) v = laws T A := by
  have sub : truth (Language.Matrix.subset a k) v = ⊤ := by
    apply top_unique
    intro p _
    rw [subAt _ _ _ ek,ea]
    exact subWrite _ _
  rw [validM,t_and,t_and,sub,top_inf_eq,t_and,allWrite _ _ _ ea,allDomain _ _ _ ek,
    allDomain _ _ _ ek]
  unfold laws
  congr 1
  · apply iInf_congr
    intro i
    simp only [applied,add_none,add_some,em,groundTest,(c.good _ (inK i))]
  congr 1
  · apply iInf_congr
    intro i
    rw [truth_imp,exWrite _ _ _ (show add v (name P (digit i)) (some a) = write A from ea)]
    simp only [applied,add_none,add_some,em,groundTest,c.need _ (inK i),
      c.answer _ (inK i) _ (inK _)]
  · apply iInf_congr
    intro i
    rw [allWrite _ _ _ (show add v (name P (digit i)) (some a) = write A from ea)]
    apply iInf_congr
    intro j
    rw [allWrite _ _ _ (show add (add v (name P (digit i))) (name P (digit j))
      (some (some a)) = write A from ea)]
    congr 1
    apply iInf_congr
    intro l
    simp only [t_and,truth_imp,t_neg,t_mem,applied,add_some,add_none,em,ea,write_mem,groundTest,
      c.reject _ _ (inK i) _ (inK j) _ (inK l)]

open Write
omit [Nonempty P] in
theorem noConst (u : Prop) (p : P) : (Value.const P u)ᶜ.atCond p ↔ ¬u :=
  ⟨fun h => h p le_rfl,fun h _ _ => h⟩

theorem lawAt (A : Table T) (p : Visible T) : (laws T A).atCond p ↔ Law A p := by
  simp only [laws,inf_at,all_at,imp_at,some_at,noConst]
  constructor
  · rintro ⟨good,hit,no⟩
    constructor
    · intro x q l a
      obtain ⟨j,e⟩ := (show Allowed (digit x) from good x q l a)
      exact ⟨j,digits e⟩
    · intro n i k q l
      let j : Fields := .inr ⟨n,i,k,k⟩
      have need : Need (digit (address j)) := ⟨n,i,k,k,rfl⟩
      obtain ⟨r,m,x,d,f⟩ := hit _ q l need q le_rfl
      obtain ⟨y,e⟩ := reply (i := i) (k := k) (y := k) f
      have eq : address (.inr ⟨n,i,k,y⟩) = x := digits e
      exact ⟨r,m,y,by rw [Write.node,eq]; exact d⟩
    · intro n i b k y l u q z s v w
      let x := address (.inl i.val)
      have both := no x _ q z v _ q le_rfl w
      by_contra e
      have bad : Reject T b (digit x) (cell i k y) (cell i l u) :=
        ⟨n,i,k,y,l,u,rfl,rfl,rfl,e⟩
      cases b
      · exact both.2 q le_rfl s bad
      · exact both.1 q le_rfl s bad
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro x q l m
      obtain ⟨j,rfl⟩ := h.exact _ q l m
      exact (show Allowed (point j) from ⟨j,rfl⟩)
    · intro x q l m r v
      obtain ⟨n,i,k,y,e⟩ := (show Need (digit x) from m)
      obtain ⟨t,d,u,f⟩ := h.total n i k r (v.trans l)
      exact ⟨t,d,address (.inr ⟨n,i,k,u⟩),f,
        (show Answers (digit x) (cell i k u) from ⟨n,i,k,y,u,e,rfl⟩)⟩
    · intro x y q l m z r v f
      have no (b : Bool) (t : Visible T) (g : t ≤ r)
          (s : (if b then A x else (A x)ᶜ).atCond t)
          (w : Reject T b (digit x) (digit y) (digit z)) : False := by
        obtain ⟨n,i,k,a,j,u,ex,ey,ez,bad⟩ := w
        obtain rfl : address (.inl i.val) = x := digits ex
        obtain rfl : address (.inr ⟨n,i,k,a⟩) = y := digits ey
        obtain rfl : address (.inr ⟨n,i,j,u⟩) = z := digits ez
        exact bad (h.compatible n i _ k a j u t (g.trans (v.trans l)) s
          (Value.down _ (g.trans v) m) (Value.down _ g f))
      exact ⟨no true,no false⟩

variable [Nonempty (Visible T)]
def record (T : Trees) [Nonempty (Visible T)] : Obj (Visible T) := write (table T)

theorem recordPacked (T : Trees) [Nonempty (Visible T)] : Packed K (record T) := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  refine Coordinates.packed_write inf _ (mk_ord_toType K).le ?_ _
  intro i
  apply packed inf
  exact Height.down (show Height.At (Order.succ K) top.val from
    (Height.at_succ inf _).mpr top.property) (inK i)

theorem compose {β γ : Type} (f : α → β) (g : β → γ) (F : Language.Matrix α) :
    (F.rename f).rename g = F.rename (g ∘ f) := by
  induction F generalizing β γ with
  | eq => rfl
  | mem => rfl
  | neg _ ih => simp only [Language.Matrix.rename,ih]
  | and _ _ ih jh => simp only [Language.Matrix.rename,ih,jh]
  | all _ _ ih =>
    simp only [Language.Matrix.rename,ih]
    have eq : Option.map g ∘ Option.map f = Option.map (g ∘ f) := by
      funext i
      cases i <;> rfl
    rw [eq]
    rfl

theorem compSlot {β : Type} (f : α → β) (a b c d : α) :
    f ∘ slots a b c d = slots (f a) (f b) (f c) (f d) := by
  funext i
  cases i <;> rfl

theorem literal (c : Catalogue Q T) (d : DecisionPattern T)
    (k m a : α) (v : α → Obj (Visible T))
    (ek : v k = domain (Visible T)) (em : v m = name (Visible T) (site K))
    (p : Visible T) :
    (truth (validM Q k m a) v).atCond p ↔ (v a =ᴮ record T).atCond p := by
  let env (x : Obj (Visible T)) := slots (domain (Visible T)) (name (Visible T) (site K)) x x
  have aux (A : Write.Table T) :
      truth (validM Q Slot.k Slot.b Slot.x) (env (write A)) = laws T A :=
    validValue c _ _ _ _ _ rfl rfl rfl
  have re : (validM Q Slot.k Slot.b Slot.x).rename (slots k m a a) = validM Q k m a := by
    simp only [validM,Language.Matrix.rename,Language.Matrix.subset,Language.Matrix.ex,
      Language.Matrix.imp,applyM,compose,compSlot,slots,Option.map_some,
      Option.map_none]
  rw [← re,truth_rename]
  have ev : v ∘ slots k m a a = env (v a) := by
    funext i
    cases i <;> simp [env,slots,ek,em]
  rw [ev]
  constructor
  · intro h
    have within : Within (v a) p :=
      (subAt Slot.x Slot.k (env (v a)) rfl p).mp
        (by rw [validM,t_and,t_and] at h; exact h.1.1)
    have eq := normalize _ within
    have h' : (truth (validM Q Slot.k Slot.b Slot.x)
        (env (write (trace (v a))))).atCond p := by
      apply truth_subst _ h
      intro i
      cases i
      · exact eq_refl _ _
      · exact eq_refl _ _
      · exact eq
      · exact eq
    rw [aux,lawAt] at h'
    exact eq_trans eq (writeExt (fun _ l => Write.unique h' d l))
  · intro h
    have t : (truth (validM Q Slot.k Slot.b Slot.x) (env (record T))).atCond p := by
      rw [record,aux,lawAt]
      exact tableLaw d p
    apply truth_subst _ t
    intro i
    cases i
    · exact eq_refl _ _
    · exact eq_refl _ _
    · exact eq_flip h
    · exact eq_flip h
end Singular.BoolSet
end
