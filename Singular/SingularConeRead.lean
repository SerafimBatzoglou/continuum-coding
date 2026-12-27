import SingularTable
/-! A cone of the direct intermediate order is the conjunction of its
bit decisions and the conditional requirements for its supported nodes. -/
noncomputable section
namespace Singular.Write
open Continuum SingularProduct Set LevelTree

variable {T : Trees} {B : ∀ n, Set (Labels n)} {p q : All T}

def masked (B : ∀ n, Set (Labels n)) (p : All T) :=
  ∀ n (i : Labels n), i ∉ B n → bit T i.1.val (!i.2) p

theorem maskDown (p q : All T) (l : q ≤ p) (h : masked B p) : masked B q :=
  fun n i no => bitDown _ _ _ _ l (h n i no)

theorem ignore (B : ∀ n, Set (Labels n)) {x : Value (All T)} (g : Generated T x) :
    Respects (project T B) (masked B) x.atCond := by
  induction g with
  | digit ξ b =>
    apply closeRespects _ _ maskDown
    intro p q _ _ l h
    exact (l.2 ξ (show p.2.val ξ ≠ none by rw [h]; simp)).trans h
  | node n i a =>
    apply closeRespects _ _ maskDown
    intro p q hp _ l h
    have valid : i ∈ B n := by
      by_contra no
      have bad := Option.some.inj ((hp n i no).symm.trans h.1)
      cases e : i.2 <;> rw [e] at bad <;> contradiction
    have e : bit T i.1.val i.2 q :=
      (l.2 _ (show p.2.val i.1.val ≠ none by rw [h.1]; simp)).trans h.1
    have hs := (l.1 n).1 (show i ∈ (omitRow (B n) (p.1 n)).supp from ⟨h.2.1,valid⟩)
    exact ⟨e,hs.1,((l.1 n).2 i ⟨h.2.1,valid⟩).trans h.2.2⟩
  | neg _ ih => exact negRespects _ _ maskDown ih
  | join _ ih => exact joinRespects _ _ maskDown ih

def active (p : All T) (n : ℕ) : Set (Labels n) :=
  {i | ¬bit T i.1.val (!i.2) p}

def Requirements (q p : All T) :=
  (∀ x b, bit T x b q → bit T x b p) ∧
   ∀ n (i : Labels n), i ∈ (q.1 n).supp → ∀ r ≤ p, bit T i.1.val i.2 r →
     (Value.close (chosen T n i ((q.1 n).val i))).atCond r

theorem direct (l : (⟨p⟩ : Visible T) ≤ ⟨q⟩) : Requirements q p := by
  constructor
  · intro x b h
    exact visibleBit x b l h
  intro n i m r k s
  have h : ((sideVal T i.1.val i.2)ᶜ ⊔ Value.close (chosen T n i ((q.1 n).val i))).atCond q := by
    apply (Value.imp_at ..).mpr
    intro t d f y v
    exact ⟨y,le_rfl,extendsChosen v ⟨(sideAt _ _ _ _).mp f,(d.1 n).1 m,(d.1 n).2 _ m⟩⟩
  have gen : Generated T ((sideVal T i.1.val i.2)ᶜ ⊔
      Value.close (chosen T n i ((q.1 n).val i))) := by
    rw [← sSup_pair]
    apply Generated.join
    rintro _ (rfl|h)
    · exact .neg (.digit _ _)
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact .node _ _ _
  exact (Value.imp_at ..).mp (l _ gen h) r k ((sideAt _ _ _ _).mpr s)

theorem bitPossible {x : Bits} {b : Bool} (h : ¬bit T x (!b) p) :
    ∃ r ≤ p, bit T x b r := by
  cases e : p.2.val x with
  | none =>
    obtain ⟨v,k,g,_⟩ := put p.2 x b e
    exact ⟨(p.1,v),⟨le_rfl,k⟩,g⟩
  | some a =>
    have ne : a ≠ !b := fun t => h (e.trans (congrArg some t))
    have eq : a = b := by cases a <;> cases b <;> simp_all
    exact ⟨p,le_rfl,e.trans (congrArg some eq)⟩

theorem fullBits (h : Requirements q p) : p.2 ≤ q.2 := by
  intro x m
  cases e : q.2.val x with
  | none => exact (m e).elim
  | some a => exact h.1 x a e

theorem meetActive (h : Requirements q p) (n : ℕ) (i : Labels n)
    (hp : i ∈ (p.1 n).supp) (hq : i ∈ (q.1 n).supp) (on : i ∈ active p n) :
    Compatible ((p.1 n).val i) ((q.1 n).val i) := by
  obtain ⟨r,k,s⟩ := bitPossible (b := i.2) (p := p) on
  obtain ⟨t,d,v⟩ := h.2 n i hq r k s r le_rfl
  exact ⟨_,((d.trans k).1 n).2 i hp,v.2.2⟩


def trim (q p : All T) : All T := (fun n =>
  ⟨(q.1 n).supp ∩ active p n,subset_univ _,
    (Cardinal.mk_le_mk_of_subset inter_subset_left).trans_lt (q.1 n).small,(q.1 n).val⟩,p.2)

theorem trimmed (h : Requirements q p) {x : Value (All T)} (g : Generated T x)
    (a : x.atCond q) : x.atCond (trim q p) := by
  have m : masked (active p) p := fun _ _ no => not_not.mp no
  have l : (q.1,p.2) ≤ q := ⟨le_rfl,fullBits (p := p) h⟩
  apply ignore (active p) g (q.1,p.2) (trim q p) m m _ (Value.down _ l a)
  refine ⟨fun n => ⟨?_,?_⟩,le_rfl⟩
  · exact fun _ k => ⟨k,k.2⟩
  · exact fun _ _ => le_rfl

theorem compatibleTrim (h : Requirements q p) : Compatible p (trim q p) := by
  have ok n : Compatible (p.1 n) ((trim q p).1 n) :=
    Product.compatible (widthInf n).le fun i e => meetActive h n i e.1 e.2.1 e.2.2
  choose f a b using ok
  exact ⟨(f,p.2),⟨a,le_rfl⟩,⟨b,le_rfl⟩⟩

theorem reqDown (h : Requirements q p) {r : All T} (l : r ≤ p) : Requirements q r :=
  ⟨fun x b u => bitDown x b _ _ l (h.1 x b u),
    fun n i m t d => h.2 n i m t (d.trans l)⟩

theorem order_iff : (⟨p⟩ : Visible T) ≤ ⟨q⟩ ↔ Requirements q p := by
  refine ⟨direct,?_⟩
  intro h x g a
  apply x.regular
  intro r l
  have u := reqDown h l
  obtain ⟨t,d,e⟩ := compatibleTrim u
  exact ⟨t,d,Value.down _ e (trimmed u g a)⟩

theorem cone_iff (p q : Visible T) :
    (Value.cone q).atCond p ↔ Requirements q.out p.out := by
  refine ⟨?_,fun h => fun r l => ⟨r,le_rfl,l.trans (order_iff.mpr h)⟩⟩
  intro c
  apply direct (p := p.out) (q := q.out)
  intro x g a
  obtain ⟨v,eq⟩ := (visibleValues x).mp g
  have d : v.atCond q := by rw [← eq] at a; exact a
  rw [← eq]
  change v.atCond p
  exact v.regular fun r l => by
    obtain ⟨s,k,m⟩ := c r l
    exact ⟨s,k,v.down m d⟩

end Singular.Write
end
