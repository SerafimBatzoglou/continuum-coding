import Continuum.NamedSupply

/-! # All competing keys, tables and branch certificates on the projected tower -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

open StationaryName
open FiniteHeight (mono strict succ)
open FiniteHeight.Tower (inf regular)
variable {H : Arithmetic (base i) (base (i+1))}
    {U : Stems m (i+1) P} {X : Cells (i+1) P} {W : Cells m P}

open Iteration.Final (reads Same selectKey row)
open FiniteHeight.Tower (triple cell bottom)

theorem reads_congr {x : Value P} {a b : Bool → Value P} (h : ∀ d, Same p (a d) (b d)) :
    Same p (reads x a) (reads x b) := by
  intro q l
  rw [reads,reads,some_at,some_at]
  constructor
  · intro m r d
    obtain ⟨s,k,i,c,g⟩ := m r d
    exact ⟨s,k,i,c,(h i _ (k.trans (d.trans l))).mp g⟩
  · intro m r d
    obtain ⟨s,k,i,c,g⟩ := m r d
    exact ⟨s,k,i,c,(h i _ (k.trans (d.trans l))).mpr g⟩

theorem ask_congr {B D : Requests i P} (h : ∀ k u v b, Same p (B k u v b) (D k u v b)) :
    Same p (ask B) (ask D) := by
  intro q l
  constructor
  · intro m r d
    obtain ⟨s,k,Z,a,c,g⟩ := m r d
    exact ⟨s,k,Z,a,c,fun j u v =>
      (reads_congr (h j u v) s (k.trans (d.trans l))).mp (g j u v)⟩
  · intro m r d
    obtain ⟨s,k,Z,a,c,g⟩ := m r d
    exact ⟨s,k,Z,a,c,fun j u v =>
      (reads_congr (h j u v) s (k.trans (d.trans l))).mpr (g j u v)⟩

theorem cert_congr {Y : Cells m P} (h : EqualCells p Y W) (t i) (e : i+t = m) (j) :
    Same p (cert Y t i e j) (cert W t i e j) := by
  induction t generalizing i j with
  | zero => rw [cert,cert]; exact ask_congr fun _ _ _ _ => hit_same h _ _
  | succ t ih => rw [cert,cert]; exact ask_congr fun _ _ _ _ => ih _ _ _

open FiniteHeight.Tower.Syntax (mu)
variable {n : ℕ} {G : Arithmetic (base 0) (base 1)}
    {T : Stems (n+1) 1 P} {L : Cells 1 P} {Y : Cells (n+1) P}

def rowValue (G : Arithmetic (base 0) (base 1)) (T : Stems m 1 P) (j : FiniteHeight.Index m)
    (A : Points m → Value P) (d : Value P) :=
  ⨅ k, reads (row A d k) fun b => pathValue (relation G (T (bottom m (j,k,b))))

theorem Built.sides (t : Built P Y G L T) (points : AllPoints P)
    {Z : Cells (n+1) P} (eq : EqualCells p Z Y) (j A d) :
    (FiniteHeight.Tower.Eval.sides Z j A d).atCond p ↔ (rowValue G T j A d).atCond p := by
  rw [FiniteHeight.Tower.Eval.sides,rowValue,all_at,all_at]
  refine forall_congr' fun k => reads_congr (fun b => ?_) _ le_rfl
  rw [← t.certificate points (Nat.add_comm 1 n)]
  exact cert_congr eq _ _ _ _

theorem Built.graph (t : Built P Y G L T) (points : AllPoints P)
    (tests : ∀ j b, BooleanTest.Eval.test P (mu (FiniteHeight.Tower.tag (j,b))) =
      lit (keyName L j) b) (j A d) :
    FiniteHeight.Tower.Eval.graph P j A d = rowValue G T j A d := by
  have key (y : Points 1 → Value P) (p : P) :
      (selectKey y).atCond p ↔ ∀ l, Same p (y l) (keyName L l) := by
    simp only [selectKey,all_at,tests,Iteration.Final.reads_iff]
  have recovery (p : P) (y) (h : (selectKey y).atCond p) : Recovered p y Y :=
    t.recover points (base_recovery (t.functional p) ((key _ _).mp h))
  apply Value.ext
  intro p
  constructor
  · intro m
    apply Value.regular
    intro q l
    obtain ⟨r,k,y,u,Z,b,v⟩ := m q l
    exact ⟨r,k,(t.sides points ((recovery r y u Z).mp b) j A d).mp v⟩
  · intro h q l
    have m := (key (keyName L) q).mpr fun _ _ _ => Iff.rfl
    have eq : EqualCells q Y Y := fun _ _ _ _ _ => Iff.rfl
    exact ⟨q,le_rfl,keyName L,m,Y,(recovery q _ m Y).mpr eq,
      (t.sides points eq j A d).mpr (Value.down _ l h)⟩

end Continuum.Preparation
end
