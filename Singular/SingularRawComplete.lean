import SingularRawSound
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

open BooleanTest.Game (left_at right_at)
def Has (U : Obj P) (p : P) (x : Z) := (name P x ∈ᴮ U).atCond p

theorem Room.lower (h : Room U p) (m : Has U p A) (n : B ∈ A) : Has U p B :=
  h.down m (inside n p)
theorem Room.put (h : Room U p) (m : Has U p A) (n : Has U p B) :
    Has U p (pr A B) := mem_subst (pairGround ..) (eq_refl _ _) (h.pair m n)
theorem Room.fields (h : Room U p) (m : Has U p (pr A B)) : Has U p A ∧ Has U p B :=
  h.parts (mem_subst (eq_flip (pairGround ..)) (eq_refl _ _) m)
theorem Room.fields3 (h : Room U p) (m : Has U p (tr A B C)) :
    Has U p A ∧ Has U p B ∧ Has U p C :=
  ⟨(h.fields (h.fields m).1).1,(h.fields (h.fields m).1).2,(h.fields m).2⟩

theorem Room.closed (H : Room U p) (a : Has U p A) (b : Has U p B)
    (i : Op) (h : raw i A B C) : Has U p C := by
  cases i with
  | pair => rcases h with rfl|rfl <;> assumption
  | prod =>
    obtain ⟨u,d,v,e,rfl⟩ := h
    exact H.put (H.lower a d) (H.lower b e)
  | rel =>
    obtain ⟨u,d,v,e,rfl,_⟩ := h
    exact H.put (H.lower a d) (H.lower b e)
  | diff => exact H.lower a h.1
  | cap => exact H.lower a h.1
  | union =>
    obtain ⟨u,d,e⟩ := h
    exact H.lower (H.lower a d) e
  | dom =>
    obtain ⟨v,d⟩ := h
    exact (H.fields (H.lower a d)).1
  | inv =>
    obtain ⟨u,v,d,rfl⟩ := h
    obtain ⟨e,f⟩ := H.fields (H.lower a d)
    exact H.put f e
  | swap =>
    obtain ⟨u,v,w,d,rfl⟩ := h
    obtain ⟨e,f,g⟩ := H.fields3 (H.lower a d)
    exact H.put (H.put e g) f
  | rot =>
    obtain ⟨u,v,w,d,rfl⟩ := h
    obtain ⟨e,f,g⟩ := H.fields3 (H.lower a d)
    exact H.put (H.put g e) f


theorem linkIn (m : pr A B ∈ C) (p : P) :
    (bSet.pair (name P A) (name P B) ∈ᴮ name P C).atCond p :=
  mem_subst (eq_flip (pairGround ..)) (eq_refl _ _) (inside m p)

theorem tripleInSet {D : Z} (m : tr A B C ∈ D) (p : P) :
    (trio (name P A) (name P B) (name P C) ∈ᴮ name P D).atCond p :=
  mem_subst (eq_flip (checkedTriple (eq_refl _ _) (eq_refl _ _) (eq_refl _ _)))
    (eq_refl _ _) (inside m p)

theorem tripleSelf (A B C : Z) (p : P) :
    (name P (tr A B C) =ᴮ trio (name P A) (name P B) (name P C)).atCond p :=
  eq_flip (checkedTriple (eq_refl _ _) (eq_refl _ _) (eq_refl _ _))

set_option maxHeartbeats 1600000 in
theorem completeRaw (i : Op) (d a b c : α) (v : α → Obj P)
    (x' : v a = name P A) (y' : v b = name P B) (z' : v c = name P C)
    (H : Room (v d) p) (hx : Has (v d) p A) (h : raw i A B C) :
    (truth (rawM i d a b c) v).atCond p := by
  cases i with
  | pair =>
    rw [rawM,truth_or,t_eq,t_eq,x',y',z']
    rcases h with rfl|rfl
    · exact left_at (eq_refl _ _)
    · exact right_at (eq_refl _ _)
  | prod =>
    obtain ⟨u,m,w,n,rfl⟩ := h
    unfold rawM
    apply witnessAt _ _ _ (name _ u) (by rw [x']; exact inside m _)
    apply witnessAt _ _ _ (name _ w) (by rw [add_some,y']; exact inside n _)
    simp only [truth_pair,add_none,add_some,z']
    exact eq_flip (pairGround ..)
  | rel =>
    obtain ⟨u,m,w,n,rfl,r⟩ := h
    unfold rawM
    apply witnessAt _ _ _ (name _ u) (by rw [x']; exact inside m _)
    apply witnessAt _ _ _ (name _ w) (by rw [add_some,y']; exact inside n _)
    simp only [t_and,inf_at,t_mem,truth_pair,add_none,add_some,z']
    exact ⟨eq_flip (pairGround ..),inside r _⟩
  | diff =>
    rw [rawM,t_and,t_neg,t_mem,t_mem,x',y',z',inf_at]
    exact ⟨inside h.1 _,fun q _ m => h.2 ((at_name ..).mp m)⟩
  | cap =>
    rw [rawM,t_and,t_mem,t_mem,x',y',z',inf_at]
    exact ⟨inside h.1 _,inside h.2 _⟩
  | union =>
    obtain ⟨u,m,n⟩ := h
    unfold rawM
    apply witnessAt _ _ _ (name _ u) (by rw [x']; exact inside m _)
    rw [t_mem,add_some,z',add_none]
    exact inside n _
  | dom =>
    obtain ⟨w,m⟩ := h
    unfold rawM
    apply witnessAt _ _ _ (name _ w) (H.fields (H.lower hx m)).2
    simp only [truth_link,add_none,add_some,z',x']
    exact linkIn m p
  | inv =>
    obtain ⟨u,w,m,rfl⟩ := h
    obtain ⟨r,s⟩ := H.fields (H.lower hx m)
    unfold rawM
    apply witnessAt _ _ _ (name _ u) s
    apply witnessAt _ _ _ (name _ w) (by exact r)
    simp only [t_and,inf_at,truth_link,truth_pair,add_none,add_some,z',x']
    exact ⟨linkIn m p,eq_flip (pairGround ..)⟩
  | swap =>
    obtain ⟨u,w,t,m,rfl⟩ := h
    obtain ⟨r,s,k⟩ := H.fields3 (H.lower hx m)
    unfold rawM ternary
    apply witnessAt _ _ _ (name _ u) r
    apply witnessAt _ _ _ (name _ w) (by exact k)
    apply witnessAt _ _ _ (name _ t) (by exact s)
    rw [t_and,inf_at]
    constructor
    · apply putTriple
      · exact H.pair r s
      · simp only [add_none,add_some,x']
        exact tripleInSet m p
    · apply putValue
      · exact H.pair r k
      · simp only [add_none,add_some,z']
        exact tripleSelf ..
  | rot =>
    obtain ⟨u,w,t,m,rfl⟩ := h
    obtain ⟨r,s,k⟩ := H.fields3 (H.lower hx m)
    unfold rawM ternary
    apply witnessAt _ _ _ (name _ u) k
    apply witnessAt _ _ _ (name _ w) (by exact r)
    apply witnessAt _ _ _ (name _ t) (by exact s)
    rw [t_and,inf_at]
    constructor
    · apply putTriple
      · exact H.pair r s
      · simp only [add_none,add_some,x']
        exact tripleInSet m p
    · apply putValue
      · exact H.pair k r
      · simp only [add_none,add_some,z']
        exact tripleSelf ..

end Singular.Absolute
end
