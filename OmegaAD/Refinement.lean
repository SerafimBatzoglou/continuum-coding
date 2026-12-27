import OmegaAD.CSRun
import OmegaAD.Ccc

/-! No-new-reals endpoint. Countable support only in this route.
The certificate, literal syntax and Boolean identification are shared
with the direct theorem. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Cardinal Forcing Preparation OmegaAD.Tree Neutral.Long Set
open Moore.Common (powerSetSize)
variable {e : Table} {T : I → Ground} {f : Paint} {B : J → Page}

structure Result (e : Table) (C : Bits) (P : Type) [Preorder P] [Nonempty P] : Prop where
  sound : Sound P
  size : #P = Forcing.Lambda
  cards : Uncollapsed P
  large : Retained P
  stays : ∀ δ, δ.IsInaccessible → Prepare.Below P δ
  quiet : Quiet P
  oldStationary : Forcing.Preserves P
  ch : powerSetSize P ℵ₀ ℵ₁ = ⊤
  higher : powerSetSize P ℵ₁ (ℵ_ 2) = ⊤
  certificate : Designated e C P
  families : Conclusions P
  semantic : Model.Semantics P
  extendible : Nonmax P

def Output (e : Table) (T : I → Ground) (C : Bits) (B : J → Page) : Prop :=
  let W := iterate e T B
  let _ := W.last
  W.Valid ∧ (∀ i, Written e T B W i) ∧
    Protected e T Final ∧ Primal e T Final ∧ Result e C Final

theorem output (as61 : AS61) (h : Preservation) (ch : Prepare.CH) (g : Prepare.GCH1)
    (base : FS.GroundCC e T) (paint : Paints e T f)
    (s : e.Single) (all : ∀ z, e.Covers z) (d : Diamond e.guess)
    (co : Cofinal B) : Output e T (bits e T f) B := by
  let W := iterate e T B
  let _ := W.last
  have a := run as61 h ch g base B
  have w : ∀ i, Written e T B W i := fun i => (a i).1
  have t : Iterates e T W univ := ⟨base,fun _ _ _ _ => trivial,fun i _ => (a i).2.2⟩
  obtain ⟨m,pr⟩ := keep h ch g t
  have u := prime co w (fun i => (a i).2.1) m.cc m.points
  have z := designated base paint s all d m.points pr u m.preserves
  have fam := conclusion m.points pr paint u s all d m.cc
    (DenseSize.of_size exact_size.le) m.preserves
  have sm (δ : Cardinal.{0}) (k : δ.IsInaccessible) := exact_size.trans_lt (lambda_lt k)
  have pow := Model.old_power (m.power exact_size.le) le_rfl
  have up := (congrArg (powerSetSize Final ℵ₁) (show Forcing.Lambda = (ℵ_ 2 : Cardinal.{0}) from g)).symm.trans pow
  exact ⟨valid w,w,pr,u,⟨m,exact_size,m.cards,retained sm,fun δ k => Prepare.stays k (sm δ k),
    m.old,m.preserves,Moore.Common.ch_value (m.ch ch),up,z,fam,Model.semantics fam,
    nonmax m.points s (rigid m.points pr paint u)⟩⟩

theorem coding (as22 : Tail.AS22) (as61 : AS61) (h : Preservation)
    (ch : Prepare.CH) (g : Prepare.GCH1) {D : I → Bits} (v : Diamond D) :
    ∃ (e : Table) (T : I → Ground) (f : Paint), e.guess = D ∧ FS.GroundCC e T ∧
      Paints e T f ∧ ∃ B, Cofinal B ∧ Output e T (bits e T f) B := by
  obtain ⟨e,r,s,all,_⟩ := dictionary_exists v
  have d : Diamond e.guess := by rwa [r]
  obtain ⟨T,f,u,w⟩ := Tail.realize as22 e d
  obtain ⟨B,co⟩ := schedule
  exact ⟨e,T,f,r,u,w,B,co,output as61 h ch g u w s all d co⟩

end OmegaAD.CS
