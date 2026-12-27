import OmegaAD.Transfer

noncomputable section
namespace OmegaAD.FS
open Continuum Forcing Selection Set Cardinal Tree Value Pattern
variable {e : Table} {T : I → Ground} {S : Rules} {N : Next} {i : J}

def put (p : Raw) (z : J × Node) (n : ℕ) : Raw where
  val w := if w = z then some n else p.val w
  fin := (p.fin.insert z).subset (by
    intro w a
    by_cases h : w = z
    · exact Or.inl h
    · exact Or.inr (by simpa [h] using a))

theorem put_below {p : Raw} {z : J × Node} {n : ℕ} (u : z ∉ p.supp) : put p z n ≤ p :=
  fun w a => by simp [put,show w ≠ z from fun h => u (h ▸ a)]

theorem put_val (p : Raw) (z : J × Node) (n : ℕ) : (put p z n).val z = some n :=
  by simp [put]

theorem put_cases {p : Raw} {z w : J × Node} {n m : ℕ} (a : (put p z n).val w = some m) :
    (w = z ∧ m = n) ∨ p.val w = some m := by
  by_cases h : w = z
  · subst w
    exact Or.inl ⟨rfl,Option.some.inj (a.symm.trans (put_val ..))⟩
  · exact Or.inr (by simpa [put,h] using a)

theorem put_exists (h : Planned (tasks e T N) S) (p : Final S) (x : Node) (k : ℕ)
    (u : (i,x) ∉ p.val.supp)
    (free : Label x.1 x.2 → ∀ y, p.val.val (i,y) ≠ some k) :
    ∃ q ≤ p, q.val = put p.val (i,x) k := by
  let z := put p.val (i,x) k
  have l : z ≤ p.val := put_below u
  refine ⟨⟨z,?_,subset_univ _⟩,l,rfl⟩
  intro j a b m r s
  by_cases f : p.val.val (j,a) = some m ∧ p.val.val (j,b) = some m
  · exact extend_valid p.property.1 l f.1 f.2
  have hit : (j,a) = (i,x) ∧ m = k ∨ (j,b) = (i,x) ∧ m = k :=
    by
      rcases put_cases r with a|a
      · exact Or.inl a
      · exact Or.inr ((put_cases s).resolve_right fun b => f ⟨a,b⟩)
  have ji : j = i := hit.elim (fun t => (Prod.mk.inj t.1).1) (fun t => (Prod.mk.inj t.1).1)
  subst j
  let v := (restrictTo S i).proj p
  refine ⟨v.val,?_,v.property.2,l.trans (cut_le _ _)⟩
  rw [h]
  refine ⟨v,?_,rfl⟩
  intro w _ t
  have d := active_typed t.1 t.2
  rcases hit with ⟨e₁,rfl⟩|⟨e₂,rfl⟩
  · obtain rfl := (Prod.mk.inj e₁).2
    rcases put_cases s with ⟨eq,_⟩|old
    · exact d.1.ne (congrArg Prod.fst (Prod.mk.inj eq).2.symm)
    · exact free d.2.1 b old
  · obtain rfl := (Prod.mk.inj e₂).2
    rcases put_cases r with ⟨eq,_⟩|old
    · exact d.1.ne (congrArg Prod.fst (Prod.mk.inj eq).2)
    · exact free d.2.2 a old

theorem assign (h : Planned (tasks e T N) S) (p : Final S) (x : Node) (k : ℕ)
    (u : (i,x) ∉ p.val.supp)
    (free : Label x.1 x.2 → ∀ y, p.val.val (i,y) ≠ some k) :
    ∃ q ≤ p, q.val.val (i,x) = some k := by
  obtain ⟨q,l,t⟩ := put_exists h p x k u free
  exact ⟨q,l,by rw [t]; exact put_val ..⟩

theorem total (h : Planned (tasks e T N) S) (p : Final S) (i : J) (x : Node) :
    ∃ q ≤ p, ∃ k, q.val.val (i,x) = some k := by
  cases d : p.val.val (i,x) with
  | some k => exact ⟨p,le_rfl,k,d⟩
  | none =>
    obtain ⟨k,m⟩ := (p.val.fin.image (fun z => (p.val.val z).getD 0)).exists_notMem
    obtain ⟨q,l,t⟩ := assign h p x k (fun a => a d) (by
      intro _ y c
      exact m ⟨(i,y),Partial.mem c,by simp [c]⟩)
    exact ⟨q,l,k,t⟩

end OmegaAD.FS
