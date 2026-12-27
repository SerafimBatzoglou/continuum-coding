import SingularViewBook
/-! Concrete intermediate order and local uniqueness for every ladder,
with arbitrary small extra forcing and selectors. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Ordinal LevelTree Set ContinuumChoice
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ} {Q X : Type} [Preorder Q]

theorem ground (L : Singular.LocalGround κ) : Arithmetic κ :=
  fun _ i l => Singular.powerGCH i (L.power i l)

theorem totalInhabited (S : Scale κ) (T : Table κ) (Q X : Type) [Preorder Q] [Nonempty Q] :
    Nonempty (Total S T Q X) := by
  have row (m) : Nonempty (Row S (rows S T) (selected S) m) := by
    obtain ⟨a⟩ := Index.nonempty (S.htInf m)
    choose x h using fun i => (rows S T m i).onto a
    refine ⟨⟨∅,empty_subset _,?_,fun i => ⟨_,a,h i⟩⟩⟩
    rw [mk_eq_zero _]
    exact aleph0_pos.trans (S.wide m)
  exact ⟨(fun m => Classical.choice (row m),Classical.choice ‹Nonempty Q›,⊤)⟩

namespace Selector
variable (E : Selector κ Q X)
abbrev Visible (S : Scale κ) (T : Table κ) := View (E.produce S T).fields
def stored (S : Scale κ) (T : Table κ) : Book κ (E.Visible S T) := (E.produce S T).small

structure Exact (S : Scale κ) (T : Table κ) : Prop where
  valid : ∀ p, (E.stored S T).Valid S.singular T p
  only : ∀ A : Book κ (E.Visible S T), ∀ p, A.Valid S.singular T p →
    ∀ q ≤ p, A.SameAt (E.stored S T) q
  generated : hull (E.stored S T).fields = Set.univ

theorem generates {P : Type} [Preorder P] (A : Book κ P) :
    hull A.small.fields = Set.univ := by
  let π := View.project A.fields
  let D := hull A.small.fields
  let R : Set (Value P) := BooleanTest.pull π '' D
  have c := hull_closed A.small.fields
  have k : ContinuumChoice.Closed R := by
    constructor
    · rintro _ ⟨v,m,rfl⟩
      refine ⟨_,c.compl m,Value.ext ?_⟩
      intro p
      constructor
      · exact fun h q l u => h _ (π.mono l) u
      · intro h q l d
        obtain ⟨t,a,b⟩ := π.lift p q l
        exact h t a (v.down b d)
    · intro V sub
      choose w m e using fun i : V => sub i.property
      exact ⟨⨆ i, w i,c.indexed m,by
        rw [BooleanTest.pull_join]
        exact le_antisymm (iSup_le fun i => (e i).le.trans (le_sSup i.property))
          (sSup_le fun t h => (e ⟨t,h⟩).ge.trans (le_iSup (fun i : V => BooleanTest.pull π (w i)) ⟨t,h⟩))⟩
  have inc : A.fields ⊆ R := by
    rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,k,y,rfl⟩)
    · exact ⟨A.small.bit i,into_hull (Or.inl (Or.inl ⟨i,rfl⟩)),rfl⟩
    · exact ⟨A.small.absent i,into_hull (Or.inl (Or.inr ⟨i,rfl⟩)),rfl⟩
    exact ⟨A.small.cell i k y,into_hull (Or.inr ⟨i,k,y,rfl⟩),rfl⟩
  apply eq_univ_of_forall
  intro v
  obtain ⟨u,m,e⟩ := hull_le k inc (View.inside v)
  have eq : u = v := Value.ext fun q =>
    show (BooleanTest.pull π u).atCond q.out ↔ (BooleanTest.pull π v).atCond q.out by rw [e]
  exact eq ▸ m

theorem exact (L : Singular.LocalGround κ) (g : Sound T) (sm : #Q ≤ S.width 0) :
    E.Exact S T := by
  refine ⟨fun p => ((E.produce S T).small_valid).mpr (E.valid L g p.out),?_,generates _⟩
  intro A p v q l
  let π := View.project (E.produce S T).fields
  have h := (Book.valid_iff π A p.out).mpr v
  have a := Book.inside A
  have test (w : E.Visible S T) (f : w ≤ q) : ∃ t ≤ w, A.SameAt (E.stored S T) t := by
    obtain ⟨y,b,c⟩ := π.lift p.out w (f.trans l)
    exact ⟨_,c,Book.unique L (ground L) g sm h (E := E) a b⟩
  have equal (u v : Value (E.Visible S T))
      (d : ∀ t, A.SameAt (E.stored S T) t → (u.atCond t ↔ v.atCond t)) :
      u.atCond q ↔ v.atCond q := by
    constructor
    · intro b
      apply v.regular
      intro w f
      obtain ⟨t,j,m⟩ := test w f
      exact ⟨_,j,(d _ m).mp (u.down (j.trans f) b)⟩
    · intro b
      apply u.regular
      intro w f
      obtain ⟨t,j,m⟩ := test w f
      exact ⟨_,j,(d _ m).mpr (v.down (j.trans f) b)⟩
  exact ⟨fun x => equal _ _ fun _ m => m.1 x,
    fun i => equal _ _ fun _ m => m.2.1 i,fun i k y => equal _ _ fun _ m => m.2.2 i k y⟩

theorem small (h : Arithmetic κ) (g : Sound T) (sq : #Q ≤ κ) (sx : #X ≤ κ) (S : Scale κ) :
    #(E.Visible S T) ≤ Order.succ κ :=
  (View.size _).trans (size _ h (forest S T g) sq sx)

theorem regular {ρ : Cardinal.{0}} (h : Arithmetic κ) (g : Sound T) (sq : #Q ≤ κ)
    (sx : #X ≤ κ) (r : RegularHeight ρ) (sm : #Q < ρ) (S : Scale κ) :
    RegularIn ρ (E.Visible S T) :=
  regularDown (View.project _) (View.onto _) (aboveQ _ h (forest S T g) sq sx r sm)

end Selector
end SingularProduct.Moving
end
