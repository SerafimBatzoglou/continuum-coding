import OmegaAD.ClubSyntax

/-! The universe-level prefix is a single finite universal block. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Value Language
variable {P : Type} [Preorder P]

structure Pack (P : Type) [Preorder P] where
  Y : Forcing.Name P
  odds : Forcing.Name P
  jump : Forcing.Name P
  finite : Forcing.Name P

def World.pack (w : World) : Pack w.P :=
  ⟨w.Y,w.unary (.u .odds),w.unary (.u .jump),w.unary (.u .finite)⟩

abbrev Clause := ∀ {P : Type} [Preorder P], Forcing.Name P → Pack P → Value P

structure Compiled (f : Clause) where
  body : Test paired initial (fun w _ => f w.A w.pack)

def applyClause (f : Clause) (A : Forcing.Name P) : Value P := ⨅ b : Pack P, f A b

def fill {M : Type _} (k A : M) (u : Aux → M) : Port → M
  | .height => k
  | .set => A
  | .u i => u i

structure PiOne where
  body : Language.Matrix Port

def PiOne.holds (t : PiOne) (k A : Literal.V) : Prop :=
  ∀ u : Aux → Literal.V, t.body.eval (· ∈ ·) (fill k A u)

def PiOne.truth [Nonempty P] (t : PiOne) (k A : SmallName.Obj P) : Value P :=
  ⨅ u : Aux → SmallName.Obj P, SmallName.truth t.body (fill k A u)

variable {f : Clause}

def Compiled.universal (d : Compiled f) : PiOne :=
  ⟨(Language.Matrix.subset .set .height).and d.body.guarded.raw.matrix⟩

theorem Compiled.test (d : Compiled f) (w : World) :
    d.body.guarded.raw.eval w Empty.elim = w.guardᶜ ⊔ f w.A w.pack :=
  Value.ext fun p => d.body.guarded.sound w p True.intro ()

def leftRel (z x : I) := ∃ y, z = ix x y
def rightRel (z y : I) := ∃ x, z = ix x y

theorem correct {w : World}
    (L : ∀ x y, w.binary (.u .left) x y = const w.P (leftRel x y))
    (R : ∀ x y, w.binary (.u .right) x y = const w.P (rightRel x y)) :
    w.guard = ⊤ := by
  apply Value.ext
  intro p
  refine iff_of_true (World.of_correct p ?_) True.intro
  intro q _ a b i
  rw [World.pair,L,R,inf_at]
  constructor
  · rintro ⟨⟨u,rfl⟩,⟨v,e⟩⟩
    exact congrArg (ix a) (ix_inj e).2
  · rintro rfl
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

theorem universal_eq {α : Type _} (H : α → Value P) (k : α → Pack P)
    (A : Forcing.Name P) (f : Clause) (h : ∀ b, ∃ i, k i = b ∧ H i = ⊤) :
    (⨅ i, (H i)ᶜ ⊔ f A (k i)) = applyClause f A := by
  apply le_antisymm
  · apply le_iInf
    intro b
    obtain ⟨i,rfl,e⟩ := h b
    exact iInf_le_of_le i (by rw [e,compl_top,bot_sup_eq])
  · exact le_iInf fun i => (iInf_le _ (k i)).trans le_sup_right

end OmegaAD.Logic
