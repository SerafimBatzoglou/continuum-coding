import OmegaAD.Rigidity

noncomputable section
namespace OmegaAD.Pattern
open Continuum
variable {a b c d u v w z : I}

theorem Four.card (h : Four a b c d) : ({a,b,c,d} : S).card = 4 := by
  obtain ⟨e,f,g⟩ := h
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [g.ne]
  · simp [f.ne,(f.trans g).ne]
  · simp [e.ne,(e.trans f).ne,((e.trans f).trans g).ne]

theorem Four.lower (h : Four a b c d) (e : u ∈ ({a,b,c,d} : S)) : a ≤ u := by
  obtain ⟨ab,bc,cd⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton] at e
  rcases e with rfl | rfl | rfl | rfl
  · exact le_rfl
  · exact ab.le
  · exact (ab.trans bc).le
  · exact ((ab.trans bc).trans cd).le

theorem Four.upper (h : Four a b c d) (e : u ∈ ({a,b,c,d} : S)) : u ≤ d := by
  obtain ⟨ab,bc,cd⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton] at e
  rcases e with rfl | rfl | rfl | rfl
  · exact ((ab.trans bc).trans cd).le
  · exact (bc.trans cd).le
  · exact cd.le
  · exact le_rfl

theorem middle (_ab : a < b) (bc : b < c) (_cd : c < d)
    (e : u ∈ ({a,b,c,d} : S)) (au : a < u) (ud : u < d) : b ≤ u ∧ u ≤ c := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at e
  rcases e with rfl | rfl | rfl | rfl
  · exact (au.ne rfl).elim
  · exact ⟨le_rfl,bc.le⟩
  · exact ⟨bc.le,le_rfl⟩
  · exact (ud.ne rfl).elim

theorem Four.unique (f : Four a b c d) (g : Four u v w z)
    (e : ({a,b,c,d} : S) = {u,v,w,z}) : a = u ∧ b = v ∧ c = w ∧ d = z := by
  have p : a = u := le_antisymm (f.lower (by rw [e]; simp)) (g.lower (by rw [← e]; simp))
  have q : d = z := le_antisymm (g.upper (by rw [← e]; simp)) (f.upper (by rw [e]; simp))
  subst u z
  obtain ⟨ab,bc,cd⟩ := f
  obtain ⟨av,vw,wd⟩ := g
  exact ⟨rfl,le_antisymm
    (middle ab bc cd (by rw [e]; simp) av (vw.trans wd)).1
    (middle av vw wd (by rw [← e]; simp) ab (bc.trans cd)).1,
    le_antisymm (middle av vw wd (by rw [← e]; simp) (ab.trans bc) cd).2
      (middle ab bc cd (by rw [e]; simp) (av.trans vw) wd).2,rfl⟩

def build (spec : I → I → I → I → Prop) : Column :=
  fun t => t.card ≤ 3 ∨ ∃ a b c d, Four a b c d ∧ t = {a,b,c,d} ∧ spec a b c d

theorem build_Q (spec : I → I → I → I → Prop) (f : Four a b c d) :
    Q (build spec) a b c d ↔ spec a b c d := by
  constructor
  · rintro (h | ⟨i,j,k,l,g,e,h⟩)
    · rw [f.card] at h
      contradiction
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := f.unique g e
      exact h
  · exact fun h => Or.inr ⟨_,_,_,_,f,rfl,h⟩

theorem build_bound (spec : I → I → I → I → Prop) (s : S) (h : build spec s) :
    s.card ≤ 4 := by
  rcases h with h | ⟨_,_,_,_,f,rfl,_⟩
  · exact h.trans (by decide)
  · exact f.card.le

theorem Rule.down {T : Column} (r : Rule T) {s t : S} (h : s ⊆ t)
    (n : s.Nonempty) (e : T t) : T s := by
  by_cases eq : s = t
  · rwa [eq]
  have l := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,eq⟩)
  have b := r.bound t e
  exact r.small s n (by omega)
end OmegaAD.Pattern
