import OmegaAD.NoSequences
import OmegaAD.Tail

/-! Deciding a countable initial segment of a name for a normal
tree. This uses no assumption that the whole relation is old. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Cardinal Value OmegaAD.Tree Set
variable {P : Type} [Preorder P] {R : Rel P} {p q : P} {d : I}

structure Segment (d : I) where
  edge : I → ℕ → I → ℕ → Prop
  typed : ∀ {a b x y}, b ≤ d → edge a x b y → a < b ∧ Label a x ∧ Label b y
  trans : ∀ {a b c x y z}, c ≤ d → edge a x b y → edge b y c z → edge a x c z
  linear : ∀ {a b c x y z}, c ≤ d → edge a x c z → edge b y c z → a < b → edge a x b y
  unique : ∀ {a b x y z}, b ≤ d → edge a x b z → edge a y b z → x = y
  project : ∀ {a b y}, b ≤ d → a < b → Label b y → ∃ x, edge a x b y
  extend : ∀ {a b x}, b ≤ d → a < b → Label a x → ∃ y, edge a x b y
  split : ∀ {a x}, inc a ≤ d → Label a x → ∀ n, ∃ y > n, edge a x (inc a) y
  separate : ∀ {c x y}, c ≤ d → c ∈ limits → x ≠ y → ∃ a i, edge a i c x ∧ ¬edge a i c y

def Read (R : Rel P) (d : I) (p : P) :=
  ∀ a ≤ d, ∀ x b, b ≤ d → ∀ y, (R a x b y).atCond p ∨ ((R a x b y)ᶜ).atCond p

theorem decide_bits (h : Quiet P) (R : Rel P) (d : I) (p : P) :
    ∃ q ≤ p, Read R d q := by
  let X := Iio (inc d) × ℕ
  let _ : Countable (Iio (inc d)) := mu_initial _
  let V (t : X × X) := R t.1.1.val t.1.2 t.2.1.val t.2.2
  obtain ⟨q,l,w⟩ := values h V p
  exact ⟨q,l,fun a m x b s y => w ((⟨a,Pattern.below_inc.mpr m⟩,x),
    ⟨b,Pattern.below_inc.mpr s⟩,y)⟩

theorem Read.back (r : Read R d p) (n : (Rel.normal R).atCond p)
    {a b x y} (l : b ≤ d) (k : q ≤ p) (h : (R a x b y).atCond q) :
    (R a x b y).atCond p := by
  have g : (Rel.typed R).atCond q := Value.down _ k n.1
  simp only [Rel.typed,all_at,imp_at] at g
  exact (r a ((g _ _ _ _ _ le_rfl h).1.le.trans l) x b l y).resolve_right
    (fun no => no _ k h)

def segment (r : Read R d p) (n : (Rel.normal R).atCond p) : Segment d := by
  have m := n
  simp only [Rel.normal,Rel.typed,Rel.trans,Rel.linear,Rel.project,Rel.extend,Rel.split,
    Rel.hausdorff,all_at,inf_at,imp_at] at m
  obtain ⟨typ,tr,lin,pr,up,sp,ha⟩ := m
  exact {
    edge := fun a x b y => (R a x b y).atCond p
    typed := fun _ t => typ _ _ _ _ p le_rfl t
    trans := fun _ a b => tr _ _ _ _ _ _ p le_rfl ⟨a,b⟩
    linear := fun _ a b k => (lin _ _ _ _ _ _ p le_rfl ⟨a,b⟩).1 p le_rfl k
    unique := fun _ a b => (lin _ _ _ _ _ _ p le_rfl ⟨a,b⟩).2 rfl
    project := by
      intro a b y l k t
      obtain ⟨_,g,x,v⟩ := (some_at ..).mp (pr a b y p le_rfl ⟨k,t⟩) p le_rfl
      exact ⟨x,r.back n l g v⟩
    extend := by
      intro a b x l k t
      obtain ⟨_,g,y,v⟩ := (some_at ..).mp (up a x b p le_rfl ⟨k,t⟩) p le_rfl
      exact ⟨y,r.back n l g v⟩
    split := by
      intro a x l t i
      obtain ⟨_,g,y,v,w⟩ := (some_at ..).mp (sp a x i p le_rfl t) p le_rfl
      exact ⟨y,v,r.back n l g w⟩
    separate := by
      intro c x y l k t
      obtain ⟨q,g,a,w⟩ := (some_at ..).mp (ha c x y p le_rfl ⟨k,t⟩) p le_rfl
      obtain ⟨z,e,i,v,h⟩ := (some_at ..).mp w q le_rfl
      exact ⟨a,i,r.back n l (e.trans g) v,fun b => h z le_rfl (Value.down _ (e.trans g) b)⟩ }

end OmegaAD.CS
