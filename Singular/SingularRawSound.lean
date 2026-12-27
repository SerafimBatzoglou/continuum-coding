import SingularAbsoluteTriples
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

def Witness (i : Op) (A B : Z) (x : Obj P) (p : P) :=
  ∃ u, raw i A B u ∧ (x =ᴮ name P u).atCond p

set_option maxHeartbeats 1600000 in
theorem soundRaw (i : Op) (d a b c : α) (v : α → Obj P)
    (x' : v a = name P A) (y' : v b = name P B)
    (h : (truth (rawM i d a b c) v).atCond p) :
    ∃ q ≤ p, Witness i A B (v c) q := by
  cases i with
  | pair =>
    rw [rawM,truth_or,t_eq,t_eq,x',y'] at h
    obtain ⟨q,l,e⟩ := chooseSide h
    exact ⟨q,l,e.elim (fun m => ⟨A,.inl rfl,m⟩) fun m => ⟨B,.inr rfl,m⟩⟩
  | prod =>
    rw [rawM,Recipe.exName _ _ _ x'] at h
    obtain ⟨q,l,⟨u,m⟩,t⟩ := (some_at ..).mp h p le_rfl
    rw [Recipe.exName _ _ _ (U := B) (by rw [add_some,y'])] at t
    obtain ⟨s,k,⟨w,n⟩,g⟩ := (some_at ..).mp t q le_rfl
    rw [truth_pair] at g
    exact ⟨s,k.trans l,_,⟨u,m,w,n,rfl⟩,eq_trans g (pairGround ..)⟩
  | rel =>
    rw [rawM,Recipe.exName _ _ _ x'] at h
    obtain ⟨q,l,⟨u,m⟩,t⟩ := (some_at ..).mp h p le_rfl
    rw [Recipe.exName _ _ _ (U := B) (by rw [add_some,y'])] at t
    obtain ⟨s,k,⟨w,n⟩,g⟩ := (some_at ..).mp t q le_rfl
    rw [t_and,truth_pair,t_mem,inf_at] at g
    exact ⟨s,k.trans l,_,⟨u,m,w,n,rfl,(at_name ..).mp g.2⟩,eq_trans g.1 (pairGround ..)⟩
  | diff =>
    rw [rawM,t_and,t_neg,t_mem,t_mem,x',y',inf_at] at h
    obtain ⟨q,l,u,m,e⟩ := (name_mem ..).mp h.1 p le_rfl
    exact ⟨q,l,u,⟨m,fun n => h.2 q l (mem_subst (eq_flip e) (eq_refl _ _) (inside n q))⟩,e⟩
  | cap =>
    rw [rawM,t_and,t_mem,t_mem,x',y',inf_at] at h
    obtain ⟨q,l,u,m,e⟩ := (name_mem ..).mp h.1 p le_rfl
    exact ⟨q,l,u,⟨m,(at_name ..).mp (mem_subst e (eq_refl _ _) (Value.down _ l h.2))⟩,e⟩
  | union =>
    rw [rawM,Recipe.exName _ _ _ x'] at h
    obtain ⟨q,l,⟨u,m⟩,t⟩ := (some_at ..).mp h p le_rfl
    rw [t_mem,add_none] at t
    obtain ⟨s,k,w,n,e⟩ := (name_mem ..).mp t q le_rfl
    exact ⟨s,k.trans l,w,⟨u,m,n⟩,e⟩
  | dom =>
    obtain ⟨q,l,u,_,g⟩ := exAt _ _ _ h
    rw [truth_link,add_some,add_some,x'] at g
    obtain ⟨s,k,w,r,m,e,_⟩ := groundParts g
    exact ⟨s,k.trans l,w,⟨r,m⟩,e⟩
  | inv =>
    obtain ⟨q,l,u,_,g⟩ := exAt _ _ _ h
    obtain ⟨s,k,w,_,t⟩ := exAt _ _ _ g
    simp only [t_and,truth_link,truth_pair,inf_at,add_some,add_none,x'] at t
    obtain ⟨r,o,v',u',m,e,f⟩ := groundParts t.1
    exact ⟨r,o.trans (k.trans l),_,⟨u',v',m,rfl⟩,
      eq_trans (Value.down _ o t.2) (checkedPair f e)⟩
  | swap =>
    obtain ⟨q,l,u,_,g⟩ := exAt _ _ _ h
    obtain ⟨s,k,w,_,t⟩ := exAt _ _ _ g
    obtain ⟨r,o,z,_,j⟩ := exAt _ _ _ t
    rw [t_and,inf_at] at j
    have out := tripleVal _ _ _ _ _ _ j.2
    have y := tripleHit _ _ _ _ _ _ j.1
    simp only [add_some,add_none,x'] at y
    obtain ⟨v',b',u',z',w',m,e,f,a'⟩ := groundTriple y
    exact ⟨v',b'.trans (o.trans (k.trans l)),_,⟨u',w',z',m,rfl⟩,
      eq_trans (Value.down _ b' out) (checkedTriple e a' f)⟩
  | rot =>
    obtain ⟨q,l,u,_,g⟩ := exAt _ _ _ h
    obtain ⟨s,k,w,_,t⟩ := exAt _ _ _ g
    obtain ⟨r,o,z,_,j⟩ := exAt _ _ _ t
    rw [t_and,inf_at] at j
    have out := tripleVal _ _ _ _ _ _ j.2
    have y := tripleHit _ _ _ _ _ _ j.1
    simp only [add_some,add_none,x'] at y
    obtain ⟨v',b',w',z',u',m,e,f,a'⟩ := groundTriple y
    exact ⟨v',b'.trans (o.trans (k.trans l)),_,⟨u',w',z',m,rfl⟩,
      eq_trans (Value.down _ b' out) (checkedTriple a' e f)⟩

end Singular.Absolute
end
