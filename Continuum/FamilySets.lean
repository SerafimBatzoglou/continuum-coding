import Continuum.ShortSets

/-! # Reading the surviving tree family with all new directed lists -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Semantics
open Cardinal Set Value SmallName SmallName.Internal LevelTree
open BooleanTest.Game (pick_at)
open BooleanTest.Truth (join)
open FiniteHeight (base Points)
open FiniteHeight.Tower (Row Tab Tree regular choices)
open FiniteHeight.Tower.Eval (Cells checkTab)
variable {P : Type} [Preorder P] [Nonempty P] {p : P}
    {κ θ ρ : Cardinal.{0}} {m i : ℕ} {I R : Type}

variable [Preorder R]

def directedTest {K : Type} (f : K → R → Value P) :=
  (⨅ k, ⨆ x, f k x) ⊓
    (⨅ x : K → R, (⨅ k, f k (x k))ᶜ ⊔ Value.const P (Directed (· ≥ ·) x))

def hasBound {K : Type} (f : K → R → Value P) :=
  ⨆ x : K → R, (⨅ k, f k (x k)) ⊓ Value.const P (∃ y, ∀ k, y ≤ x k)

def closedSet (θ : Cardinal.{0}) (P R : Type) [Preorder P] [Nonempty P] [Preorder R] :=
  ⨅ a : Index θ, ((domain P (Iio a)).binary (domain P R) fun f =>
    directedTest f ⊓ (hasBound f)ᶜ)ᶜ

theorem closed_of (h : ClosedAt θ P R) : closedSet θ P R = ⊤ := by
  rw [closedSet,forall_top]
  intro a
  rw [Coordinates.binary_eq]
  apply top_unique
  intro p _ q _ t
  obtain ⟨r,_,f,u,b⟩ := (some_at ..).mp t q le_rfl
  simp only [directedTest,inf_at,all_at,imp_at] at u
  obtain ⟨s,k,g,m,n⟩ := h (Index.small a) f r u.1 (fun w l x => u.2 x w l)
  exact b s k (pick_at g ⟨(all_at ..).mpr m,n⟩)

theorem nodes_of {T : LevelTree ρ} (h : closedSet θ Unit T.Node = ⊤) :
    NodeClosed θ T := by
  intro K f size d
  obtain ⟨a,⟨e⟩⟩ := domain_length size
  rw [closedSet,forall_top] at h
  have c := h a
  rw [Coordinates.binary_eq,compl_iSup,forall_top] at c
  let F (i : Iio a) (x) := Value.const Unit (x = f (e.symm i))
  have b := c F
  rw [compl_inf,compl_compl] at b
  have tot : (directedTest F).atCond () := by
    simp only [directedTest,inf_at,all_at,join,imp_at]
    refine ⟨fun i => ⟨_,rfl⟩,?_⟩
    intro x _ _ g i j
    obtain ⟨k,l,r⟩ := d (e.symm i) (e.symm j)
    have eq (v) : x v = f (e.symm v) := g v
    exact ⟨e k,by rwa [eq,eq,e.symm_apply_apply],by rwa [eq,eq,e.symm_apply_apply]⟩
  have bound := (imp_at ..).mp (show ((directedTest F)ᶜ ⊔ hasBound F).atCond () by
    rw [b]; trivial) () le_rfl tot
  rw [hasBound,join] at bound
  obtain ⟨x,g,s⟩ := bound
  obtain ⟨y,l⟩ : ∃ y, ∀ i, y ≤ x i := s
  refine ⟨y,fun i => ?_⟩
  have eq : x (e i) = f (e.symm (e i)) := (all_at ..).mp g (e i)
  simpa only [eq,e.symm_apply_apply] using l (e i)

variable {T : I → LevelTree ρ}

def family (θ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] (T : I → LevelTree ρ) :=
  Value.const P ((∀ i, (T i).Normal) ∧ (∀ i, (T i).Splitting) ∧
    ∀ i h, #((T i).level h) ≤ θ) ⊓
  (short P θ I ⊓ ((⨅ i, closedSet θ P (T i).Node) ⊓
   (⨅ u : Set I, ⨅ _ : #u < θ,
    short P θ (Σ i : u, (T i.val).Node) ⊓ chain ρ P (Slice T u))))

theorem family_of (h : FamilyLaw θ P T) : family θ P T = ⊤ := by
  simp only [family,inf_eq_top_iff,const_top,forall_top,chain_iff]
  exact ⟨⟨h.normal,h.split,h.width⟩,old_of_lists h.lists _,fun i => closed_of (h.nodes i),
    fun u s => ⟨old_of_lists h.lists _,h.slices u s⟩⟩

theorem family_read (reg : RegularHeight ρ) (h : family θ Unit T = ⊤) :
    FamilyLaw θ Unit T := by
  simp only [family,inf_eq_top_iff,const_top,forall_top,chain_iff] at h
  obtain ⟨⟨a,b,c⟩,_,d,m⟩ := h
  exact .of_slices ⟨a,b,c,fun i => nodes_of (d i),
    fun u s => (preserved_truth reg).mp (m u s).2⟩ (lists_unit _) (fun u s => (m u s).2)


end Continuum.Preparation.Semantics
end
