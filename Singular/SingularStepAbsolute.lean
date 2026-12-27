import SingularOpAbsolute
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

theorem lower (d a m n : α) (v : α → Obj P)
    (e : v a = name P A) (s : v m = name P B)
    (H : ∀ q ≤ p, Room (v d) q) (hb : (v m ∈ᴮ v d).atCond p)
    (hn : (v n ∈ᴮ v d).atCond p) (h : (truth (lowerM d a m n) v).atCond p)
    (b : C ∈ step A B) : (name P C ∈ᴮ v n).atCond p := by
  rw [lowerM,t_and,inf_at] at h
  obtain ⟨u,h⟩ := h
  rw [t_and,inf_at] at h
  obtain ⟨w,h⟩ := h
  rw [t_and,inf_at] at h
  obtain ⟨t,h⟩ := h
  rw [t_and,inf_at] at h
  have enter {D : Z} (g : D ∈ B) (q : P) : (name P D ∈ᴮ v m).atCond q := by
    rw [s]; exact inside g _
  rcases step_mem.mp b with rfl|rfl|k|⟨x,k,j⟩|⟨x,k,y,l,i,rfl⟩
  · rw [← e]; exact u
  · rw [← s]; exact w
  · exact allAt _ _ _ t (enter k p)
  · exact allAt _ _ _ (allAt _ _ _ h.1 (enter k p)) (inside j _)
  · have g := allAt _ _ _ (allAt _ _ _ h.2 (enter k p)) (u := name P y) (by exact enter l p)
    have f := (eachAt ..).mp g i (listed i)
    apply Value.regular
    intro q le
    obtain ⟨r,o,z,mz,a'⟩ := exAt _ _ _ (Value.down _ le f)
    have b' := o.trans le
    have room := H r b'
    have cx := room.down (Value.down _ b' hb) (enter k r)
    have cy := room.down (Value.down _ b' hb) (enter l r)
    have cz := room.down (Value.down _ b' hn) mz
    have cert := opExact i (some (some (some d))) (some (some none)) (some none) none (add (add (add v (name P x)) (name P y)) z)
      (A := x) (B := y) (by rfl) (by rfl) (fun u l => H u (l.trans b'))
      cx cy cz a'
    exact ⟨r,o,mem_subst cert (eq_refl _ _) mz⟩

theorem upper (d a m z : α) (v : α → Obj P)
    (e : v a = name P A) (s : v m = name P B)
    (H : ∀ q ≤ p, Room (v d) q) (hb : (v m ∈ᴮ v d).atCond p)
    (hz : (v z ∈ᴮ v d).atCond p) (h : (truth (upperM d a m z) v).atCond p) :
    ∃ q ≤ p, ∃ t ∈ step A B, (v z =ᴮ name P t).atCond q := by
  rw [upperM,truth_or,t_eq,e] at h
  obtain ⟨q,l,f|f⟩ := chooseSide h
  · exact ⟨q,l,A,step_mem.mpr (.inl rfl),f⟩
  rw [truth_or,t_eq,s] at f
  obtain ⟨r,u,g|g⟩ := chooseSide f
  · exact ⟨r,u.trans l,B,step_mem.mpr (.inr (.inl rfl)),g⟩
  rw [truth_or,t_mem,s] at g
  obtain ⟨w,k,j|j⟩ := chooseSide g
  · obtain ⟨t,y,x,mx,b⟩ := (name_mem ..).mp j w le_rfl
    exact ⟨t,y.trans (k.trans (u.trans l)),x,step_mem.mpr (.inr (.inr (.inl mx))),b⟩
  rw [truth_or,Recipe.exName _ _ _ s] at j
  obtain ⟨t,y,c|c⟩ := chooseSide j
  · obtain ⟨i,d',⟨x,mx⟩,j⟩ := (some_at ..).mp c t le_rfl
    rw [t_mem,add_none] at j
    obtain ⟨o,b,x',m',v'⟩ := (name_mem ..).mp j i le_rfl
    exact ⟨o,b.trans (d'.trans (y.trans (k.trans (u.trans l)))),x',
      step_mem.mpr (.inr (.inr (.inr (.inl ⟨x,mx,m'⟩)))),v'⟩
  rw [Recipe.exName _ _ _ s] at c
  obtain ⟨i,d',⟨x,mx⟩,j⟩ := (some_at ..).mp c t le_rfl
  rw [Recipe.exName _ _ _ (U := B) (by rw [add_some,s])] at j
  obtain ⟨o,b,⟨y',my⟩,v'⟩ := (some_at ..).mp j i le_rfl
  obtain ⟨r',k',op',a'⟩ := someOpAt _ _ _ v'
  have le := k'.trans (b.trans (d'.trans (y.trans (k.trans (u.trans l)))))
  rw [s] at hb
  have H' := H r' le
  have cx := H'.down (Value.down _ le hb) (inside mx r')
  have cy := H'.down (Value.down _ le hb) (inside my r')
  let v₁ := add (add v (name P x)) (name P y')
  have cert := opExact op' (some (some d)) (some none) none (some (some z)) v₁
    (A := x) (B := y') rfl rfl (fun t j => H t (j.trans le))
    cx cy (Value.down _ le hz) a'
  exact ⟨_,le,_,step_mem.mpr (.inr (.inr (.inr (.inr ⟨x,mx,y',my,op',rfl⟩)))),cert⟩

end Singular.Absolute
end
