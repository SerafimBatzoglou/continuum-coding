import OmegaAD.Reach

/-! An extra promise may have an unrelated dimension. A common
projection of all words in its starting requirements is enough. -/
noncomputable section
namespace OmegaAD.Spec
open Set OmegaAD.Tree
variable {T : Ground} {p : Cond T} {Γ : Promise T} {δ : I}

theorem raise (p : Cond T) (l : p.ht ≤ δ) :
    ∃ q ≤ p, q.ht = δ ∧ q.book = p.book := by
  obtain ⟨q,e,g,w,_⟩ := reaches T δ p l δ le_rfl ∅ finite_empty (by simp [Room])
  exact ⟨q,e,g,w⟩

def Common (p : Cond T) (Γ : Promise T) (v : Word ℕ) :=
  ∀ H ∈ Γ.family Γ.start, ∀ w ∈ H, Word.map (T.anc p.ht Γ.start) w = v

theorem adjoin (l : p.ht < Γ.start) {v : Word ℕ} (b : v.Above (p.pay p.ht))
    (d : Common p Γ v) :
    ∃ q ≤ p, q.ht = Γ.start ∧ q.book = insert Γ p.book := by
  obtain ⟨ε,u,h,w⟩ := margin univ (finite_univ : (univ : Set (Fin v.n)).Finite)
    (fun i => v.price i - p.pay p.ht (v.node i)) (fun i _ => sub_pos.mpr (b i))
  obtain ⟨q,e,k,f⟩ := raise p l.le
  have j := l.trans_eq k.symm
  let r := Cond.compress e u h
  have g : Γ.start = r.ht := k.symm
  have ok : ∀ H ∈ Γ.family r.ht, Fulfills H (r.pay r.ht) := by
    intro H a s m
    obtain ⟨t,y,z⟩ := Γ.disperses _ H a s m
    have d' : Word.map (T.anc p.ht q.ht) t = v := by
      have i := d H (g.symm ▸ a) t y
      exact (congrArg (fun b => Word.map (T.anc p.ht b) t) k).trans i
    have y' : ∀ i, p.pay p.ht ((Word.map (T.anc p.ht q.ht) t).node i) + ε ≤
        (Word.map (T.anc p.ht q.ht) t).price i := by
      rw [d']
      exact fun i => le_sub_iff_add_le'.mp (w i (mem_univ i))
    exact ⟨t,y,z,fun i => (Cond.capped e u h j _).trans_le (y' i)⟩
  exact ⟨r.add Γ g.le ok,(r.add_le Γ g.le ok).trans (Cond.compress_le e u h),
    k,congrArg (insert Γ) f⟩

end OmegaAD.Spec
