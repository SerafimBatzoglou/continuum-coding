import SingularRankCert
noncomputable section
namespace Singular.Ranks
open Continuum Godel Syntax

variable {W : Type 1} {α : Type} {v : Env W α}
    {q r : W → Q} {d i : W → Z} {P : W → Q → Prop}

theorem all_iff (δ : Z) (p : Q → Prop) :
    All δ p ↔ ∀ a ∈ δ, ∀ b ∈ δ, ∀ x ∈ δ, ∀ y ∈ δ, p ⟨a,b,x,y⟩ :=
  ⟨fun h _ a _ b _ x _ y => h _ ⟨a,b,x,y⟩,fun h _ k => h _ k.1 _ k.2.1 _ k.2.2.1 _ k.2.2.2⟩
theorem some_iff (δ : Z) (p : Q → Prop) :
    SomeQ δ p ↔ ∃ a ∈ δ, ∃ b ∈ δ, ∃ x ∈ δ, ∃ y ∈ δ, p ⟨a,b,x,y⟩ := by
  constructor
  · rintro ⟨⟨a,b,x,y⟩,⟨c,e,u,z⟩,h⟩
    exact ⟨a,c,b,e,x,u,y,z,h⟩
  · rintro ⟨a,c,b,e,x,u,y,z,h⟩
    exact ⟨⟨a,b,x,y⟩,⟨c,e,u,z⟩,h⟩

theorem synAll (h : Term v d) (k : Built (more (more (more (more v))))
    (fun w => P w.1.1.1.1 ⟨w.1.1.1.2,w.1.1.2,w.1.2,w.2⟩)) :
    Built v (fun w => All (d w) (P w)) := by
  simp only [all_iff]
  apply every h
  apply every
  · buildMatrix
  apply every
  · buildMatrix
  apply every
  · buildMatrix
  exact k

theorem synSome (h : Term v d) (k : Built (more (more (more (more v))))
    (fun w => P w.1.1.1.1 ⟨w.1.1.1.2,w.1.1.2,w.1.2,w.2⟩)) :
    Built v (fun w => SomeQ (d w) (P w)) := by
  simp only [some_iff]
  apply one h
  apply one
  · buildMatrix
  apply one
  · buildMatrix
  apply one
  · buildMatrix
  exact k

macro "quadStep" : tactic =>
  `(tactic| first
    | apply synAll | apply synSome | apply synEarlier | apply synLine | apply synBelow
    | (apply And.intro) | (unfold Arguments) | matrixStep)

set_option maxHeartbeats 800000 in
theorem synRankAt (δ : Term v d) (g : Arguments v q) (b : Term v i) (s : Arguments v r) :
    Built v (fun w => RankAt (d w) (q w) (i w) (r w)) := by
  obtain ⟨a₁,b₁,x₁,y₁⟩ := g
  obtain ⟨a₂,b₂,x₂,y₂⟩ := s
  unfold RankAt
  repeat' quadStep

set_option maxHeartbeats 800000 in
theorem synRanking (δ : Term v d) (g : Arguments v q) :
    Built v (fun w => Ranking (d w) (q w)) := by
  obtain ⟨a,b,x,y⟩ := g
  unfold Ranking
  repeat' first | apply synRankAt | quadStep

end Singular.Ranks
end
