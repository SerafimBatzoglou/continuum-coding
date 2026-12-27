import SingularSignalSentence
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Sentence
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def Valid (q : Quiz → V) :=
  let o := q (.inl .o)
  let s := q (.inl .s)
  let u := q (.inl .u)
  let b := q (.inr false)
  let d := q (.inr true)
  Guard mem o s (q (.inl .k)) u ∧ mem b s ∧ mem d s ∧ Step mem u o b ∧ Step mem u b d

def Reads (f : Existential Input) (q : Quiz → V) (b x w : V) :=
  Checks.Ord mem b ∧ Checks.Subset mem x (q (.inl .k)) ∧ f.check.eval mem (call q b x w)

theorem task_iff (f : Existential Input) (q : Quiz → V) (p : Out → V) :
    (compile f).body.eval mem (Sum.elim q p) ↔
    (Valid q → Escape mem (q (.inl .s)) (p (.inl .escape)) ∨
      (Checks.Subset mem (p (.inl .real)) (q (.inl .o)) ∧ ¬mem (p (.inl .real)) (q (.inl .collection))) ∧
      (Checks.Subset mem (q (.inl .x)) (q (.inl .k)) →
        Reads f q (p (.inl .index)) (q (.inl .x)) (p (.inl .witness))) ∧
      (Checks.Ord mem (q (.inl .b)) → Reads f q (q (.inl .b)) (p (.inr false)) (p (.inr true))) ∧
      (Reads f q (q (.inl .b)) (q (.inl .x)) (q (.inl .w)) ∧
       Reads f q (q (.inl .b)) (q (.inl .y)) (q (.inl .v)) → q (.inl .x) = q (.inl .y))) := by
  simp [compile,task,trial,Valid,read,Reads,guardM,stepM,escapeM,Guard,Step,Escape,call_comp]

theorem consequence (f : Existential Input) (h : (compile f).holds mem) :
    ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = Order.succ K := by
  obtain ⟨s,u,l,no⟩ := valid
  obtain ⟨m,m₁,m₂⟩ := (l.2.2.1 _ l.2.1).2.2.2
  obtain ⟨d,d₁,d₂⟩ := (l.2.2.1 _ m₁).2.2.2
  let q (Y b x y w v : V) : Quiz → V :=
    Sum.elim (question zero s top u Y b x y w v) (fun j => if j then d else m)
  let G := Reads f (q zero zero zero zero zero zero)
  have answerAt (Y b x y w v : V) : ∃ p : Out → V,
      (Checks.Subset mem (p (.inl .real)) zero ∧ ¬ mem (p (.inl .real)) Y) ∧
      (Checks.Subset mem x top → G (p (.inl .index)) x (p (.inl .witness))) ∧
      (Checks.Ord mem b → G b (p (.inr false)) (p (.inr true))) ∧
      (G b x w ∧ G b y v → x = y) := by
    obtain ⟨p,t⟩ := h (q Y b x y w v)
    exact ⟨p,((task_iff f _ _).mp t ⟨l,m₁,d₁,m₂,d₂⟩).resolve_left (no _)⟩
  have fresh (Y : V) : ∃ z, Checks.Subset mem z zero ∧ ¬mem z Y := by
    obtain ⟨p,u,_⟩ := answerAt Y zero zero zero zero zero
    exact ⟨_,u⟩
  have upper : 2 ^ K ≤ Order.succ K := by
    apply via_graph (fun b x => ∃ w, G b x w)
    · intro x hx
      obtain ⟨p,_,g,_⟩ := answerAt zero zero x zero zero zero
      exact ⟨_,(g hx).1,_,g hx⟩
    rintro b x y ⟨w,a⟩ ⟨v,t⟩
    obtain ⟨_,_,_,_,j⟩ := answerAt zero b x y w v
    exact j ⟨a,t⟩
  have low := (fresh_iff _).mp fresh
  rw [zero_card] at low
  exact fun _ i j => le_antisymm ((power_le_power_left two_ne_zero j).trans upper)
    (low.trans (power_le_power_left two_ne_zero i))

theorem plateau (h : sigma.holds (Rel (Height.At (Order.succ K)))) :
    ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = Order.succ K := by
  rw [← height] at h
  exact consequence core h

end Singular.Signal.Sentence
end
