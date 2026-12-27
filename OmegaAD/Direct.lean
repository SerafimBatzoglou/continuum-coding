import OmegaAD.Nonmax

/-! The direct coding theorem. The parameters e,T,f belong to the
ground data. Only the height parameter is in the two membership formulas. -/
noncomputable section
namespace OmegaAD
open Continuum Forcing Preparation OmegaAD.Tree Value Pattern Logic Cardinal StationaryName

structure Designated (e : Table) (C : Bits) (P : Type) [Preorder P] [Nonempty P] : Prop where
  single : e.Single
  covers : ∀ z, e.Covers z
  guesses : Diamond e.guess
  before : valid tests (check Unit C) = ⊤
  after : valid tests (check P C) = ⊤
  unique : ∀ v p, (valid tests v).atCond p → Interprets (P := P) v e p
  old : ∀ on b, members on (check P (coords.Build on e (Tracks C b))) = ⊤

variable {P : Type} [Preorder P] [Nonempty P] {T : I → Ground} {e : Table} {f : Paint}

theorem old_ground (base : FS.GroundCC e T) (paint : Paints e T f) :
    valid tests (check Unit (bits e T f)) = ⊤ := by
  have pr : Roots.Preserves e T Unit := by
    intro D ok t
    obtain ⟨i,j,n,w,l,m⟩ := base D ok (fun i => (t i).2)
    exact ⟨i,j,n,((),w),⟨le_rfl,l⟩,⟨le_rfl,m⟩⟩
  exact certificate paint pr.protectedTrees.survive

theorem designated (base : FS.GroundCC e T) (paint : Paints e T f)
    (s : e.Single) (all : ∀ z, e.Covers z) (g : Diamond e.guess)
    (cp : ClosurePoints ℵ₁ P) (pr : Protected e T P) (prime : Primal e T P)
    (pres : Forcing.Preserves P) : Designated e (bits e T f) P := by
  have H := rigid cp pr paint prime
  have ok := certificate paint pr.survive
  refine ⟨s,all,g,old_ground base paint,ok,fun _ _ => H.interpret cp,?_⟩
  intro on b
  rw [identified]
  apply H.member cp s all ok
  rintro rfl
  exact ground_tracks_stationary pres g _ _

namespace FS

structure Output (e : Table) (C : Bits) (S : Rules) : Prop where
  chain : ChainCondition ℵ₁ (Final S)
  size : #(Final S) ≤ Forcing.Lambda
  cards : Uncollapsed (Final S)
  large : Retained (Final S)
  realLower : ManyReals (Final S)
  realUpper : Enumerates (Final S) ℵ₀ Forcing.Lambda
  power : Enumerates (Final S) ℵ₁ Forcing.Lambda
  certificate : Designated e C (Final S)
  families : Conclusions (Final S)
  extendible : Nonmax (Final S)

theorem output (as61 : AS61) (base : GroundCC e T) (paint : Paints e T f)
    (s : e.Single) (all : ∀ z, e.Covers z) (g : Diamond e.guess)
    {book : J → Book} {S : Rules} (co : Cofinal book)
    (h : Planned (tasks e T (list book)) S) : Output e (bits e T f) S := by
  have pr := final_cc as61 base h
  have cc := ccc pr
  have m := prime co cc h
  have d := designated base paint s all g (cp_cc cc) pr.protectedTrees m (preserves_cc cc)
  have k := stage_size S Set.univ
  have u := upper cc
  exact ⟨cc,k,uncollapsed cc,retained (fun _ w => k.trans_lt (lambda_lt w)),
    lower h,u.1,u.2,d,solve as61 base paint s all g co h,
    nonmax (cp_cc cc) s (rigid (cp_cc cc) pr.protectedTrees paint m)⟩

theorem direct (as22 : Tail.AS22) (as61 : AS61) {D : I → Bits} (g : Diamond D) :
    ∃ (e : Table) (T : I → Ground) (f : Paint), e.guess = D ∧ GroundCC e T ∧ Paints e T f ∧
      ∃ (book : J → Book) (S : Rules), Cofinal book ∧ Planned (tasks e T (list book)) S ∧
        Output e (bits e T f) S := by
  obtain ⟨e,w,s,c,_⟩ := dictionary_exists g
  have d : Diamond e.guess := by rwa [w]
  obtain ⟨T,f,u,v⟩ := Tail.realize as22 e d
  obtain ⟨book,co⟩ := schedule
  obtain ⟨S,h⟩ := plan (tasks e T (list book))
  exact ⟨e,T,f,w,u,v,book,S,co,h,output as61 u v s c d co h⟩

end FS
end OmegaAD
