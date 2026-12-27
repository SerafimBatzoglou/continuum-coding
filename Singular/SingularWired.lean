import SingularFlags
/-! Both coordinates carried by the displayed selector factor the exact order. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Set Value
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ}
    {Q X : Type} [Preorder Q] {e : Wiring κ Q X}
abbrev Stage (S : Scale κ) (T : Table κ) (e : Wiring κ Q X) :=
  (select e).Visible S T

theorem inhabited (S : Scale κ) (T : Table κ) (e : Wiring κ Q X) [Nonempty Q] :
    Nonempty (Stage S T e) :=
  (totalInhabited S T Q X).map View.mk

theorem col (p : Stage S T e) (x : X) (b : Bool) :
    (signed (((select e).stored S T).bit (e (.inr x))) b).atCond p ↔
      p.out.2.2.val x = some b := by
  have h : (signed (((select e).stored S T).bit (e (.inr x))) b).atCond p ↔
      (signed (select e (e (.inr x))) b).atCond p.out.2 := by
    cases b
    · constructor
      · intro a v l d
        exact a ⟨(p.out.1,v)⟩ ((View.project _).mono (show (p.out.1,v) ≤ p.out from ⟨le_rfl,l⟩)) d
      · intro a q l d
        have no : ((select e).produce S T).bit (e (.inr x)) ∈
            (select e).algebra S T := ContinuumChoice.into_hull (Or.inl (Or.inl ⟨_,rfl⟩))
        have k : (((select e).produce S T).bit (e (.inr x)))ᶜ.atCond p.out :=
          fun _ z u => a _ z.2 u
        exact (l _ ((ContinuumChoice.hull_closed _).compl no) k) _ le_rfl d
    · rfl
  rw [h,wired]
  exact ⟨readCohen,cohenSigned⟩

theorem start (s : Sep Q) (p : Stage S T e) (q : Q) :
    (((select e).stored S T).bit (e (.inl q))).atCond p ↔ p.out.2.1 ≤ q := by
  change (select e (e (.inl q))).atCond p.out.2 ↔ _
  rw [wired]
  exact coneAt s _ _

def extrasProjection (s : Sep Q) (S : Scale κ) (T : Table κ) (e : Wiring κ Q X) :
    Projection (Stage S T e) (Q × Cohen X Bool) where
  proj p := p.out.2
  mono := by
    intro p r l
    refine ⟨(start s p r.out.2.1).mp ((((select e).stored S T).bit (e (.inl r.out.2.1))).down l ((start s r _).mpr le_rfl)),?_⟩
    intro x m
    change p.out.2.2.val x = r.out.2.2.val x
    cases h : r.out.2.2.val x with
    | none => exact (m h).elim
    | some b => exact (col p x b).mp ((signed _ _).down l ((col r x b).mpr h))
  lift p q l :=
    ⟨⟨(p.out.1,q)⟩,(View.project _).mono (show (p.out.1,q) ≤ p.out from ⟨le_rfl,l⟩),le_rfl⟩

def startProjection (s : Sep Q) (S : Scale κ) (T : Table κ) (e : Wiring κ Q X) :
    Projection (Stage S T e) Q :=
  Iteration.Prescribe.compose (extrasProjection s S T e) first

theorem ontoStart (s : Sep Q) (S : Scale κ) (T : Table κ) (e : Wiring κ Q X) [Nonempty Q] :
    Function.Surjective (startProjection s S T e).proj := by
  intro q
  obtain ⟨p⟩ := totalInhabited S T Q X
  exact ⟨⟨(p.1,q,⊤)⟩,rfl⟩

theorem distinct {e : Wiring κ Q (Columns κ)}
    (p : Stage S T e) (x y : Index κ) (d : x ≠ y) : ∃ q ≤ p, ∃ n,
      (((select e).stored S T).bit (e (.inr (x,n)))).atCond q ∧
      (((select e).stored S T).bit (e (.inr (y,n))))ᶜ.atCond q := by
  obtain ⟨r,k,n,u,v⟩ := Cohen.separate p.out.2.2 x y d
  let q : Stage S T e := ⟨(p.out.1,p.out.2.1,r)⟩
  exact ⟨q,(View.project _).mono (show q.out ≤ p.out from ⟨le_rfl,le_rfl,k⟩),
    n,(col q _ true).mpr u,(col q _ false).mpr v⟩

end SingularProduct.Moving
end
